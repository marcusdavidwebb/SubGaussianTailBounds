import SingularValueBounds.GeneralUpper.RowTail
import SingularValueBounds.KL.Certificates.Enclosures
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1500000

def slopeScale (L : ℝ) : ℝ := 2*1.113^2*L
def rate : ℝ := 0.48

lemma rate_pos : 0 < rate := by norm_num [rate]
lemma scale_ge {L : ℝ} (hL : 0 ≤ L) : 2.47*L ≤ slopeScale L := by
  unfold slopeScale
  linarith
lemma scale_pos {L : ℝ} (hL : 0 < L) : 0 < slopeScale L :=
  (mul_pos (by norm_num) hL).trans_le (scale_ge hL.le)

lemma normalizedMean_eq_exp {K : ℝ} (hK : 0 < K) :
    1/K^2 = Real.exp (2-2*logParameter K) := by
  rw [show 2 - 2*logParameter K = -(2*Real.log K) by unfold logParameter; ring,
    Real.exp_neg, show (2:ℝ) = (2:ℕ) from rfl, Real.exp_nat_mul, Real.exp_log hK, one_div]

lemma exp_le_power_of_range {L : ℝ} (hL1 : 1 ≤ L) (hL3 : L ≤ 3) :
    Real.exp (2*L-2) ≤ L^6 := by
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hlog := Real.one_sub_inv_le_log_of_pos hL
  have h : (L-1)/3 ≤ 1 - L⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_sub_iff_add_le).mpr
    have he : ((L-1)/3 + 1/L)*L ≤ 1*L := by
      rw [add_mul, div_mul_cancel₀ _ hL.ne']
      nlinarith only [mul_nonneg (show 0 ≤ L-1 by linarith) (show 0 ≤ 3-L by linarith)]
    exact le_of_mul_le_mul_right he hL
  calc
    _ ≤ Real.exp ((6:ℝ)*Real.log L) := Real.exp_le_exp.mpr (by linarith only [h, hlog])
    _ = L^6 := by rw [show (6:ℝ) = (6:ℕ) from rfl, Real.exp_nat_mul, Real.exp_log hL]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ}

lemma shift_moments_integrable (hY : AEMeasurable Y μ) (hY0 : ∀ ω, 0 ≤ Y ω)
    (htail : ∀ x, 0 ≤ x → μ.real {ω | x < Y ω} ≤ 5*Real.exp (-(rate*x)))
    (n : ℕ) : Integrable (fun ω => Y ω^n) μ := by
  cases n with
  | zero => simp
  | succ n => exact (exponential_tail_moment hY hY0 (by norm_num) rate_pos htail n).1

theorem high_order_of_bounded_log (hY : AEMeasurable Y μ) (hY0 : ∀ ω, 0 ≤ Y ω)
    {L : ℝ} (hL1 : 1 ≤ L) (hL3 : L ≤ 3)
    (htail : ∀ x, 0 ≤ x → μ.real {ω | x < Y ω} ≤ 5*Real.exp (-(rate*x)))
    (j : ℕ) (hj : 16 ≤ j) :
    (∫ ω, Y ω^j ∂μ) ≤ Real.exp (2-2*L)*(j.factorial:ℝ)*(slopeScale L)^(j-1) := by
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hJ : j-1+1 = j := by omega
  have hraw := (exponential_tail_moment hY hY0 (by norm_num) rate_pos htail (j-1)).2
  rw [hJ] at hraw
  apply hraw.trans
  apply (div_le_iff₀ (pow_pos rate_pos _)).mpr
  have hB : 0 ≤ 2.47*L := by positivity
  have hsmall := pow_le_pow_left₀ hB (scale_ge hL.le) (j-1)
  have hs : (5 : ℝ) * Real.exp (2*L-2) ≤ (2.47*L)^(j-1) * rate^j := by
    have hcoef : (5 : ℝ) ≤ ((2.47*rate)^j)/2.47 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2.47)).mpr
      exact (by norm_num [rate] : (5:ℝ)*2.47 ≤ (2.47*rate)^16).trans
        (pow_le_pow_right₀ (by norm_num [rate]) hj)
    have hp := (exp_le_power_of_range hL1 hL3).trans
      (pow_le_pow_right₀ hL1 (show 6 ≤ j-1 by omega))
    have he : (2.47*L)^(j-1)*rate^j = (2.47*rate)^j/2.47 * L^(j-1) := by
      have hpow : (2.47:ℝ)^j = (2.47:ℝ)^(j-1)*2.47 := by
        simpa only [hJ] using pow_succ (2.47:ℝ) (j-1)
      rw [mul_pow, mul_pow, hpow]
      ring
    rw [he]
    exact mul_le_mul hcoef hp (Real.exp_nonneg _) (by positivity)
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hsmall (pow_nonneg rate_pos.le _))
  have he : Real.exp (2-2*L)*Real.exp (2*L-2)=1 := by
    rw [← Real.exp_add, show 2-2*L+(2*L-2)=0 by ring, Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_left hs'
    (show 0 ≤ Real.exp (2-2*L)*(j.factorial:ℝ) by positivity)
  nlinarith only [hh, congrArg (fun t : ℝ => 5*(j.factorial:ℝ)*t) he]

def shiftFactor (n : ℕ) : ℝ := ((n:ℝ)+0.5)^n/(n.factorial:ℝ)

private lemma shiftFactor_step (n : ℕ) (hn : 2 ≤ n) :
    shiftFactor (n+1) ≤ 4*shiftFactor n := by
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hden : 0 < (n:ℝ)+0.5 := by positivity
  have hden' : 0 < (n:ℝ)+1 := by positivity
  have hnum : 0 < (n:ℝ)+1.5 := by positivity
  let a := ((n:ℝ)+1.5)/((n:ℝ)+0.5)
  have ha0 : 0 < a := div_pos hnum hden
  have ha : (n:ℝ)*Real.log a ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha0) hn0
    apply h.trans
    change (n:ℝ)*(((n:ℝ)+1.5)/((n:ℝ)+0.5)-1) ≤ 1
    rw [div_sub_one (ne_of_gt hden), ← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hap : a^n ≤ 3 := by
    rw [← Real.exp_log ha0, ← Real.exp_nat_mul]
    exact (Real.exp_le_exp.mpr ha).trans (by
      have := Real.exp_one_lt_d9
      linarith)
  have hb : ((n:ℝ)+1.5)/((n:ℝ)+1) ≤ 4/3 :=
    (div_le_iff₀ hden').mpr (by linarith)
  have hab : a^n*(((n:ℝ)+1.5)/((n:ℝ)+1)) ≤ 4 := by
    have h := mul_le_mul hap hb (div_nonneg hnum.le hden'.le) (by norm_num : (0:ℝ)≤3)
    linarith
  have he : shiftFactor (n+1) = shiftFactor n*a^n*(((n:ℝ)+1.5)/((n:ℝ)+1)) := by
    unfold shiftFactor a
    have hbase : ((n+1:ℕ):ℝ)+0.5 = (n:ℝ)+1.5 := by push_cast; ring
    rw [hbase, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_pow, pow_succ]
    field_simp [hden.ne', hden'.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  rw [he, mul_assoc, mul_comm 4]
  exact mul_le_mul_of_nonneg_left hab (by unfold shiftFactor; positivity)

private lemma shiftFactor_bound (n : ℕ) (hn : 2 ≤ n) :
    shiftFactor n ≤ (25/8)*(4:ℝ)^(n-2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [shiftFactor]
  | succ n hn ih =>
    refine (shiftFactor_step n hn).trans ?_
    rw [show n+1-2 = (n-2)+1 by omega, pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 4)]

lemma exp_four_ge_fifty : (50 : ℝ) ≤ Real.exp 4 := by
  refine le_trans ?_ (Certificates.expTaylor_le_exp 10 (by norm_num))
  norm_num [Certificates.expTaylor, Finset.sum_range_succ, Nat.factorial_succ]

private lemma exp_endpoint_ge_132 : (132 : ℝ) ≤ Real.exp 4.892 := by
  refine le_trans ?_ (Certificates.expTaylor_le_exp 14 (by norm_num))
  norm_num [Certificates.expTaylor, Finset.sum_range_succ, Nat.factorial_succ]

lemma scale_rate_pos {L : ℝ} (hL : 3 ≤ L) (B : ℝ) (hB : B = slopeScale L) :
    0 < rate - 1/B := by
  have hr := scale_ge (show 0 ≤ L by linarith)
  rw [← hB] at hr
  have hB0 : 0 < B := by linarith
  have hi : 1/B ≤ 1/7.41 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  norm_num [rate] at *
  linarith

lemma shift_excess_ratio {L : ℝ} (hL : 3 ≤ L) (n : ℕ) (hn : 2 ≤ n) :
    (5*rate/(rate-1/slopeScale L)^2) *
      Real.exp (2*L-2-rate*((n:ℝ)+0.5)*slopeScale L) * shiftFactor n ≤ 0.48 := by
  let B := slopeScale L
  have hB1 : 2.47*L ≤ B := scale_ge (by linarith)
  have hB2 : 7.41 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hr := scale_rate_pos hL B rfl
  have hr0 : 0 < rate-1/(7.41:ℝ) := by norm_num [rate]
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7.41) hB2
  have hconst : 5*rate/(rate-1/B)^2 ≤ 5*rate/(rate-1/7.41)^2 :=
    div_le_div_of_nonneg_left (by positivity [rate_pos]) (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le (by linarith) _)
  have he0 : 2*L-2-rate*2.5*B ≤ -4.892 := by
    unfold rate
    linarith only [hB1, hL]
  have he1 : Real.exp (2*L-2-rate*2.5*B) ≤ 1/132 := by
    refine (Real.exp_le_exp.mpr he0).trans ?_
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) exp_endpoint_ge_132
  have hE : (4:ℝ) ≤ Real.exp (rate*B) := by
    refine (show (4:ℝ) ≤ rate*B+1 by unfold rate; linarith).trans ?_
    simpa only [add_comm] using (Real.add_one_le_exp (rate*B))
  have hpower : (4:ℝ)^(n-2)*Real.exp (-((n-2:ℕ):ℝ)*(rate*B)) ≤ 1 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hE (n-2)
    rw [← Real.exp_nat_mul] at h
    apply (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans
    rw [← Real.exp_add, show ((n-2:ℕ):ℝ)*(rate*B) + -((n-2:ℕ):ℝ)*(rate*B) = 0 by ring,
      Real.exp_zero]
  have he : Real.exp (2*L-2-rate*((n:ℝ)+0.5)*B) =
      Real.exp (2*L-2-rate*2.5*B)*Real.exp (-((n-2:ℕ):ℝ)*(rate*B)) := by
    rw [← Real.exp_add]
    congr 1
    rw [Nat.cast_sub (show 2 ≤ n from hn)]
    push_cast
    ring
  change 5*rate/(rate-1/B)^2 * Real.exp (2*L-2-rate*((n:ℝ)+0.5)*B)*shiftFactor n ≤ 0.48
  rw [he]
  have hh := shiftFactor_bound n hn
  have ha0 : 0 ≤ shiftFactor n := by unfold shiftFactor; positivity
  have hnonneg : 0 ≤ 5*rate/(rate-1/B)^2 * Real.exp (2*L-2-rate*2.5*B) *
      Real.exp (-((n-2:ℕ):ℝ)*(rate*B)) := by positivity [rate_pos]
  rw [← mul_assoc (5*rate/(rate-1/B)^2)]
  refine (mul_le_mul_of_nonneg_left hh hnonneg).trans ?_
  let c := 5*rate/(rate-1/B)^2
  let v := Real.exp (2*L-2-rate*2.5*B)
  let r := Real.exp (-((n-2:ℕ):ℝ)*(rate*B))
  change c*v*r*((25/8)*4^(n-2)) ≤ 0.48
  have hmul := mul_le_mul_of_nonneg_right hconst (Real.exp_nonneg (2*L-2-rate*2.5*B))
  have hv := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 5*rate/(rate-1/7.41)^2 by positivity [rate_pos])
  have hc : c*v ≤ 5*rate/(rate-1/7.41)^2*(1/132) := hmul.trans hv
  have hh' : c*v*(25/8)*(4^(n-2)*r) ≤ 5*rate/(rate-1/7.41)^2*(1/132)*(25/8)*1 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hc (by norm_num)) hpower
      (by positivity) (by positivity [rate_pos])
  calc
    c*v*r*(25/8*4^(n-2)) = c*v*(25/8)*(4^(n-2)*r) := by ring
    _ ≤ _ := hh'
    _ ≤ 0.48 := by norm_num [rate]

end
end SingularValueBounds.KL.GeneralUpper
