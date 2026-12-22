import SingularValueBounds.GeneralUpper.RowScalar
import Mathlib.Data.Nat.Choose.Bounds

open MeasureTheory
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1600000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ}

/-- Bound the positive excess using the moments of (Y-u)₊ and the binomial formula. -/
lemma moment_step_cutoff (hY : AEMeasurable Y μ) (hY0 : ∀ ω, 0 ≤ Y ω)
    (htail : ∀ x, 0 ≤ x → μ.real {ω | x < Y ω} ≤ 5*Real.exp (-(rate*x)))
    {B u : ℝ} (hB : 0 < B) (hrB : 0 < rate - 1/B) (hu : 0 < u)
    (n : ℕ) (hn : (n:ℝ) ≤ u/B) :
    (∫ ω, Y ω^(n+1) ∂μ) ≤ u*(∫ ω, Y ω^n ∂μ) +
      (5*rate/(rate-1/B)^2)*Real.exp (-(rate*u))*u^n := by
  let V := fun ω => max (Y ω-u) 0
  let A := 5*Real.exp (-(rate*u))
  let q := 1/(B*rate)
  have hV k := exponential_tail_positive_part_moment hY (show (0:ℝ) ≤ 5 by norm_num)
    rate_pos hu.le htail k
  have hq0 : 0 ≤ q := by dsimp [q]; positivity [rate_pos]
  have hq1 : q < 1 := by
    apply (div_lt_one (mul_pos hB rate_pos)).mpr
    have h := (div_lt_iff₀ hB).mp (show 1/B < rate by linarith)
    nlinarith only [h]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := fun k : ℕ => u^(n-k) * (n.choose k : ℝ)
  have hC k : 0 ≤ C k := by dsimp [C]; positivity
  have hpoint (ω : Ω) :
      Y ω^(n+1) ≤ u*Y ω^n + ∑ k ∈ Finset.range (n+1), C k * V ω^(k+1) := by
    have hn0 := pow_nonneg (hY0 ω) n
    have he : (∑ k ∈ Finset.range (n+1), C k * V ω^(k+1)) = V ω*(V ω+u)^n := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [C, pow_succ]
      ring
    rw [he, pow_succ]
    by_cases hh : Y ω ≤ u
    · have hv : V ω = 0 := max_eq_right (sub_nonpos.mpr hh)
      rw [hv, zero_mul, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right hh hn0
    · have hv : V ω = Y ω-u := max_eq_left (sub_nonneg.mpr (le_of_not_ge hh))
      rw [hv, sub_add_cancel]
      ring_nf
      exact le_rfl
  have hint : Integrable (fun ω => ∑ k ∈ Finset.range (n+1), C k * V ω^(k+1)) μ :=
    integrable_finsetSum _ (fun k _ => (hV k).1.const_mul _)
  have hI := shift_moments_integrable hY hY0 htail
  have h := integral_mono (hI (n+1)) ((hI n).const_mul u |>.add hint) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add ((hI n).const_mul u) hint, integral_const_mul, integral_finsetSum] at h
  swap
  · exact fun k _ => (hV k).1.const_mul _
  refine h.trans (add_le_add_right ?_ _)
  have hterms :
      (∑ k ∈ Finset.range (n+1), ∫ ω, C k * V ω^(k+1) ∂μ) ≤
        ∑ k ∈ Finset.range (n+1), (A*u^n/rate)*(((k:ℝ)+1)*q^k) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hb : (n.choose k : ℝ) ≤ (u/B)^k/(k.factorial:ℝ) :=
      (Nat.choose_le_pow_div k n).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _) (Nat.cast_nonneg _))
    have hI' := mul_le_mul_of_nonneg_left (hV k).2 (hC k)
    rw [integral_const_mul]
    refine hI'.trans ?_
    have hb' := mul_le_mul_of_nonneg_left hb (pow_nonneg hu.le (n-k))
    have hBnd := mul_le_mul_of_nonneg_right hb'
      (show 0 ≤ A * ((k+1).factorial:ℝ)/rate^(k+1) by positivity [rate_pos])
    refine hBnd.trans_eq ?_
    have hf : (k.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp : u^(n-k)*u^k = u^n := by rw [← pow_add, Nat.sub_add_cancel hk']
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ rate, div_pow]
    unfold q
    rw [div_pow, mul_pow, one_pow]
    field_simp [hf, pow_ne_zero k hB.ne', pow_ne_zero k rate_pos.ne', rate_pos.ne']
    rw [← hp]
    ring
  refine hterms.trans ?_
  rw [← Finset.mul_sum]
  have hqabs : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hgeom := hasSum_choose_mul_geometric_of_norm_lt_one 1 hqabs
  have hs :
      (∑ k ∈ Finset.range (n+1), ((k:ℝ)+1)*q^k) ≤ 1/(1-q)^2 := by
    rw [← hgeom.tsum_eq]
    convert! hgeom.summable.sum_le_tsum (Finset.range (n+1))
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 k)) using 1
    simp
  have hmult := mul_le_mul_of_nonneg_left hs (show 0 ≤ A*u^n/rate by positivity [rate_pos])
  refine hmult.trans_eq ?_
  have he : 1-q = (rate-1/B)/rate := by
    unfold q
    field_simp [hB.ne', rate_pos.ne']
  rw [he, div_pow]
  unfold A
  field_simp [rate_pos.ne', hrB.ne']

theorem higher_of_large_log (hY : AEMeasurable Y μ) (hY0 : ∀ ω, 0 ≤ Y ω)
    {L : ℝ} (hL : 3 ≤ L)
    (htail : ∀ x, 0 ≤ x → μ.real {ω | x < Y ω} ≤ 5*Real.exp (-(rate*x)))
    (hsecond : (∫ ω, Y ω^2 ∂μ) ≤ Real.exp (2-2*L) *
      (Real.exp (2-2*L) + 2*slopeScale L)) (n : ℕ) (hn : 2 ≤ n) :
    (∫ ω, Y ω^(n+1) ∂μ) ≤ Real.exp (2-2*L)*((n+1).factorial:ℝ)*(slopeScale L)^n := by
  let B := slopeScale L
  let p := Real.exp (2-2*L)
  have hB0 : 0 < B := scale_pos (by linarith)
  have hB1 : 7.41 ≤ B := by
    have h := scale_ge (show 0 ≤ L by linarith)
    change 2.47*L ≤ B at h
    linarith
  have hp0 : 0 < p := Real.exp_pos _
  have hr := scale_rate_pos hL B rfl
  have hp : p ≤ 1/50 := by
    have hh := Real.exp_le_exp.mpr (show 2-2*L ≤ -4 by linarith)
    refine hh.trans ?_
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) exp_four_ge_fifty
  have hstep (j : ℕ) (hj : 2 ≤ j) :
      (∫ ω, Y ω^(j+1) ∂μ) ≤ ((j:ℝ)+0.5)*B*(∫ ω, Y ω^j ∂μ) + 0.48*p*(j.factorial:ℝ)*B^j := by
    let u := ((j:ℝ)+0.5)*B
    have hu : 0 < u := by dsimp [u]; positivity
    have hj' : (j:ℝ) ≤ u/B := by dsimp [u]; rw [mul_div_cancel_right₀ _ hB0.ne']; linarith
    have hi := moment_step_cutoff hY hY0 htail hB0 hr hu j hj'
    refine hi.trans (add_le_add_right ?_ _)
    have h := shift_excess_ratio hL j hj
    have hMult := mul_le_mul_of_nonneg_right h
      (show 0 ≤ p*(j.factorial:ℝ)*B^j by positivity)
    have hE : Real.exp (2*L-2-rate*u)*p = Real.exp (-(rate*u)) := by
      unfold p
      rw [← Real.exp_add]
      congr 1
      ring
    change _ ≤ 0.48*p*(j.factorial:ℝ)*B^j
    rw [← mul_assoc (0.48:ℝ), ← mul_assoc (0.48:ℝ) p] at hMult
    refine le_trans ?_ hMult
    unfold shiftFactor u
    rw [mul_pow, mul_assoc rate ((j:ℝ)+0.5) (slopeScale L)]
    have hCoeff : (j.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    change 5*rate/(rate-1/B)^2 * Real.exp (-(rate*(((j:ℝ)+0.5)*B))) *
        (((j:ℝ)+0.5)^j * B^j) ≤
      (5*rate/(rate-1/B)^2) * Real.exp (2*L-2-rate*(((j:ℝ)+0.5)*B)) *
        (((j:ℝ)+0.5)^j/(j.factorial:ℝ)) * (p * (j.factorial:ℝ) * B^j)
    apply le_of_eq
    calc
      _ = (5*rate/(rate-1/B)^2) * (Real.exp (2*L-2-rate*u)*p) *
            (((j:ℝ)+0.5)^j * B^j) := by rw [hE]
      _ = _ := by dsimp [u]; field_simp [hCoeff]
  change (∫ ω, Y ω^(n+1) ∂μ) ≤ p*((n+1).factorial:ℝ)*B^n
  induction n, hn using Nat.le_induction with
  | base =>
    have hs := hstep 2 (by decide)
    norm_num at hs ⊢
    have hsecond' : (∫ ω, Y ω^2 ∂μ) ≤ p*(p+2*B) := hsecond
    have hs' := mul_le_mul_of_nonneg_left hsecond' (show 0 ≤ (5/2:ℝ)*B by positivity)
    have hbp : 2.5*p ≤ 0.04*B := by linarith only [hp, hB1]
    have hpB := mul_le_mul_of_nonneg_right hbp (mul_nonneg hp0.le hB0.le)
    linarith only [hs, hs', hbp, hpB]
  | succ n hn ih =>
    have hs := hstep (n+1) (by omega)
    have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ ((n+1:ℕ):ℝ) + 0.5 by positivity)
    have hh := mul_le_mul_of_nonneg_left h hB0.le
    rw [Nat.factorial_succ (n+1), Nat.cast_mul, Nat.cast_succ]
    have hgain : 0 ≤ 0.02 * p * ((n+1).factorial:ℝ) * B^(n+1) := by positivity
    rw [pow_succ B n] at hs ⊢ hgain
    push_cast at hs hh hgain ⊢
    linarith only [hs, hh, hgain]

end
end SingularValueBounds.KL.GeneralUpper
