import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import SingularValueBounds.UnitUpper.Laguerre
import SingularValueBounds.UnitUpper.RootOrder
import SingularValueBounds.UnitUpper.Stopping

/-! # The common polynomial and its first two coefficients -/

namespace SubGaussian.UpperTails

section CommonRatio

open Polynomial Real

/-- Ratios for the expansion of the mean polynomial at a common second
moment matrix. At degree zero there is no next polynomial. -/
noncomputable def commonRatio (m n : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  if j < n then
    √((n:ℝ)/m) * (m-j:ℕ) * (evolve (m-(j+1)) (X^(n-(j+1)))).eval x /
      (evolve (m-j) (X^(n-j))).eval x
  else 0

variable {m n j : ℕ} {x : ℝ}

@[simp] lemma commonRatio_last (m n : ℕ) (x : ℝ) : commonRatio m n x n = 0 :=
  if_neg (by omega)

lemma commonRatio_zero (hn : 1 ≤ n) (hnm : n ≤ m) (x : ℝ) :
    commonRatio m n x 0 = sharpRatio m n x := by
  have hm := hn.trans hnm
  have h : √((n:ℝ)/m) * m = √m * √n := by
    rw [sqrt_div (Nat.cast_nonneg _)]
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
  simp only [commonRatio, if_pos (show 0 < n from hn), Nat.sub_zero, zero_add, h, sharpRatio]

private lemma reduced_pos (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) (j : ℕ) :
    0 < (evolve (m-j) (X^(n-j))).eval x := by
  by_cases h : n ≤ j
  · simp [Nat.sub_eq_zero_of_le h]
  exact (evolve_X_pow_bounds (by omega) (Nat.sub_le_sub_right hnm j) le_rfl
    (le_trans (by gcongr <;> omega) hx)).1

lemma commonRatio_pos (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) (hj : j < n) :
    0 < commonRatio m n x j := by
  have hn := Nat.zero_lt_of_lt hj
  have hm := hn.trans_le hnm
  have ht := Nat.sub_pos_of_lt (hj.trans_le hnm)
  have h₁ := reduced_pos hnm hx (j+1)
  have h₂ := reduced_pos hnm hx j
  rw [commonRatio, if_pos hj]
  positivity

lemma commonRatio_nonneg (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) (j : ℕ) :
    0 ≤ commonRatio m n x j := by
  by_cases hj : j < n
  · exact (commonRatio_pos hnm hx hj).le
  · rw [commonRatio, if_neg hj]

private lemma ratio_mul (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) (hj : j < n) :
    commonRatio m n x j * (evolve (m-j) (X^(n-j))).eval x =
      √m * √n * (1 - j / (m:ℝ)) * (evolve (m-(j+1)) (X^(n-(j+1)))).eval x := by
  have hm := (Nat.zero_lt_of_lt hj).trans_le hnm
  rw [commonRatio, if_pos hj, div_mul_cancel₀ _ (reduced_pos hnm hx j).ne',
    sqrt_div (Nat.cast_nonneg n), Nat.cast_sub (hj.le.trans hnm)]
  congr 1
  field_simp
  rw [sq_sqrt (Nat.cast_nonneg _)]

private lemma ratio_product (hn : 1 ≤ n) (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x)
    (hj : j ≤ n) :
    √m * √n * (1 - j / (n:ℝ)) * commonRatio m n x j *
      (evolve (m-j) (X^(n-j))).eval x =
      (m-j:ℕ) * (n-j:ℕ) * (evolve (m-(j+1)) (X^(n-(j+1)))).eval x := by
  rcases hj.eq_or_lt with rfl | hj
  · simp
  have hm := hn.trans hnm
  rw [mul_assoc, ratio_mul hnm hx hj, Nat.cast_sub hj.le, Nat.cast_sub (hj.le.trans hnm),
    ← mul_assoc, mul_mul_mul_comm (√m * √n), ← sq (√m * √n), mul_pow, sq_sqrt (Nat.cast_nonneg _),
    sq_sqrt (Nat.cast_nonneg _)]
  field_simp

/-- The recurrence before dividing by 1 − j/m. -/
theorem commonRatio_recurrence (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) (hj : j < n) :
    let ρ := commonRatio m n x
    let A := (x - m - n) / (√m * √n)
    ρ j * (A + (2*(j:ℝ)+1)/(√m*√n) - (1 - ((j:ℝ)+1)/n)*ρ (j+1)) =
      1 - (j:ℝ)/m := by
  intro ρ A
  have hn := Nat.zero_lt_of_lt hj
  have hm := hn.trans_le hnm
  let q := fun k => (evolve (m-k) (X^(n-k))).eval x
  let p := √m * √n
  have hp : 0 < p := by unfold p; positivity
  have hrec := congrArg (fun f : Polynomial ℝ => f.eval x)
    (laguerre_recurrence (m-(j+1)) (n-(j+1)))
  have hmj : m-(j+1)+1 = m-j := by omega
  have hnj : n-(j+1)+1 = n-j := by omega
  simp only [hmj, hnj, Nat.sub_sub, eval_sub, eval_mul, eval_X, eval_add, eval_natCast,
    eval_one] at hrec
  have hprod := ratio_product hn hnm hx (j := j+1) hj
  rw [← hprod] at hrec
  have he : ((m-(j+1):ℕ):ℝ) + (n-(j+1):ℕ) + 1 = (m:ℝ)+n-(2*j+1:ℝ) := by
    rw [Nat.cast_sub (show j+1 ≤ m by omega), Nat.cast_sub (show j+1 ≤ n by omega)]
    push_cast
    ring
  rw [he, Nat.cast_add, Nat.cast_one] at hrec
  have hq : q j = p * (A + (2*(j:ℝ)+1)/p - (1 - ((j:ℝ)+1)/n)*ρ (j+1)) * q (j+1) := by
    unfold q ρ A p
    rw [hrec, mul_sub (√m * √n) (_ + _) _, mul_add,
      mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
    ring
  apply mul_right_cancel₀ (mul_pos hp (reduced_pos hnm hx (j+1))).ne'
  have heq := ratio_mul hnm hx hj
  change ρ j * q j = p * (1-(j:ℝ)/m) * q (j+1) at heq
  rw [hq] at heq
  unfold p q at *
  linarith only [heq]

/-- Subtract two neighbouring recurrences before normalising the
coefficient of the next ratio. -/
lemma commonRatio_difference (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) (hj : j+1 < n) :
    let ρ := commonRatio m n x
    (1-(j:ℝ)/m) * (ρ j - ρ (j+1)) =
      ρ j / m + ρ j * ρ (j+1) * (2 / (√m * √n) + ρ (j+2) / n +
        (1-((j:ℝ)+1)/n)*(ρ (j+1) - ρ (j+2))) := by
  intro ρ
  have h₀ := commonRatio_recurrence hnm hx (show j < n by omega)
  have h₁ := commonRatio_recurrence hnm hx hj
  dsimp only at h₀ h₁
  push_cast at h₁
  unfold ρ
  simp only [div_eq_mul_inv] at h₀ h₁ ⊢
  linarith only [congrArg (fun z : ℝ => z * commonRatio m n x (j+1)) h₀,
    congrArg (fun z : ℝ => z * commonRatio m n x j) h₁]

lemma commonRatio_decreasing (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) (j : ℕ) :
    commonRatio m n x (j+1) ≤ commonRatio m n x j := by
  by_cases hj : j+1 < n
  · have hn := Nat.zero_lt_of_lt hj
    have hm := hn.trans_le hnm
    have hb : j ≤ n-1 := by omega
    clear hj
    induction hb using Nat.decreasingInduction with
    | self =>
      rw [Nat.sub_add_cancel (show 1 ≤ n from hn)]
      rw [commonRatio_last]
      exact commonRatio_nonneg hnm hx _
    | of_succ j hj ih =>
      have hjn : j+1 < n := by omega
      have hjm : (j:ℝ) < m := by exact_mod_cast (show j < m by omega)
      have hsub : 0 < 1 - (j:ℝ)/m :=
        sub_pos.mpr ((div_lt_one (by positivity)).mpr hjm)
      have hsub' : 0 ≤ 1 - ((j:ℝ)+1)/n :=
        sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hjn.le))
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ hsub
      rw [commonRatio_difference hnm hx hjn]
      have h₀ := commonRatio_nonneg hnm hx j
      have h₁ := commonRatio_nonneg hnm hx (j+1)
      have h₂ := commonRatio_nonneg hnm hx (j+2)
      have hδ := sub_nonneg.mpr (show commonRatio m n x (j+2) ≤ _ from ih)
      positivity
  · rw [commonRatio, if_neg hj]
    exact commonRatio_nonneg hnm hx _

theorem commonRatio_antitone (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) :
    Antitone (commonRatio m n x) := antitone_nat_of_succ_le (commonRatio_decreasing hnm hx)

end CommonRatio

section CommonGap

open Real

variable {m n j : ℕ} {x h : ℝ}

/-- The dimension constraints on the scale h. -/
theorem common_scale (hn : 1 ≤ n) (hnm : n ≤ m)
    (hh₃ : h^3 = ((√m + √n)/(√m * √n))^2) :
    h^3 = 1 / (m:ℝ) + 1 / (n:ℝ) + 2 / (√m * √n) ∧
    1 ≤ n*h^3 ∧ 4 ≤ m*h^3 := by
  have hm := hn.trans hnm
  have hs : √n ≤ √m := sqrt_le_sqrt (by exact_mod_cast hnm)
  have he : h^3 * ((m:ℝ) * n) = (√m + √n)^2 := by
    rw [hh₃, div_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt (Nat.cast_nonneg _),
      div_mul_cancel₀ _ (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hh₃]
    field_simp
    rw [add_sq]
    simp only [sq_sqrt (Nat.cast_nonneg _)]
    ring_nf
    rw [sq_sqrt (Nat.cast_nonneg _), sq_sqrt (Nat.cast_nonneg _)]
    ring
  · apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
    linarith only [he, sq_sqrt (Nat.cast_nonneg m),
      pow_le_pow_left₀ (sqrt_nonneg m) (le_add_of_nonneg_right (sqrt_nonneg n)) 2]
  · apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
    linarith only [he, sq_sqrt (Nat.cast_nonneg n),
      pow_le_pow_left₀ (show 0 ≤ 2 * √n by positivity) (show 2*√n ≤ √m + √n by linarith) 2]

/-- Keep the factor 1−j/m in the difference identity. The error term
can then be bounded by ρⱼ h³ without estimating a separate rational function. -/
private lemma gap_step (hn : 1 ≤ n) (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x)
    (hh₃ : h^3 = 1 / (m:ℝ) + 1 / (n:ℝ) + 2 / (√m * √n))
    (hρ : commonRatio m n x 0 ≤ 1) (hj : j+1 < n) :
    let ρ := commonRatio m n x
    (1-(j:ℝ)/m) * (ρ j - ρ (j+1)) ≤
      ρ j * h^3 + ρ j * ρ (j+1) * ((1-(j:ℝ)/m) * (ρ (j+1) - ρ (j+2))) := by
  intro ρ
  have hm := hn.trans hnm
  have hpos := commonRatio_nonneg hnm hx
  have hanti := commonRatio_antitone hnm hx
  have h₁ : ρ (j+1) ≤ 1 := (hanti (Nat.zero_le _)).trans hρ
  have h₂ : ρ (j+2) ≤ 1 := (hanti (Nat.zero_le _)).trans hρ
  have h₃ : 0 ≤ ρ (j+1) - ρ (j+2) := sub_nonneg.mpr (hanti (Nat.le_succ _))
  have hjm : (j:ℝ)/m ≤ ((j:ℝ)+1)/n := by gcongr; linarith
  rw [commonRatio_difference hnm hx hj, hh₃, mul_add]
  have hbase : ρ (j+1) * (2 / (√m*√n) + ρ (j+2)/n) ≤ 2 / (√m*√n) + 1/n := by
    have h₂' := hpos (j+2)
    exact (mul_le_of_le_one_left (add_nonneg (by positivity)
      (div_nonneg h₂' (Nat.cast_nonneg _))) h₁).trans (by gcongr)
  have hfactor := mul_le_mul_of_nonneg_right (sub_le_sub_left hjm 1) h₃
  have hterm := mul_le_mul_of_nonneg_left hfactor (mul_nonneg (hpos j) (hpos (j+1)))
  unfold ρ at *
  simp only [div_eq_mul_inv] at hterm hbase ⊢
  linarith only [hterm, mul_le_mul_of_nonneg_left hbase (hpos j)]

private lemma geometric_tail {r : ℝ} {J : ℕ} (hh : 0 < h) (hh' : h ≤ 0.05)
    (hr : 0 ≤ r) (hd : 0.60*h ≤ 1-r) (hJ : 1 ≤ J*h^2) :
    (r^2)^J ≤ 0.01*h^3 := by
  have hr' : r ≤ exp (-(0.6*h)) := by linarith only [hd, add_one_le_exp (-(0.6*h))]
  calc
    _ ≤ (exp (-(0.6*h))^2)^J := by gcongr
    _ ≤ exp (-(1.2/h)) := by
      rw [sq, ← exp_add, ← exp_nat_mul, exp_le_exp]
      apply le_of_mul_le_mul_right _ hh
      rw [neg_mul, div_mul_cancel₀ _ hh.ne']
      linarith only [hJ]
    _ ≤ _ := by
      have h₁ : 2.5^12 ≤ exp (0.6/h) := by
        refine (pow_le_pow_left₀ (by norm_num) (show 2.5 ≤ exp 1 by
          linarith only [exp_one_gt_d9]) 12).trans ?_
        rw [← exp_nat_mul, exp_le_exp, le_div_iff₀ hh]
        norm_num
        linarith
      have h₂ : (0.2/h)^3 ≤ exp (0.6/h) := by
        refine (pow_le_pow_left₀ (by positivity) (show 0.2/h ≤ exp (0.2/h) by
          linarith only [add_one_le_exp (0.2/h)]) 3).trans_eq ?_
        rw [← exp_nat_mul]
        ring_nf
      have h₃ := mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le
      rw [← exp_add, show 0.6/h + 0.6/h = 1.2/h by ring] at h₃
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity))
      field_simp
      norm_num

/-- Iterate the difference bound up to the ceiling of h⁻². -/
theorem common_gap (hn : 1 ≤ n) (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x)
    (hh : 0 < h) (hh' : h ≤ 0.05) (hh₃ : h^3 = ((√m + √n)/(√m * √n))^2)
    (hd : 0.60*h ≤ 1 - commonRatio m n x 0) :
    let ρ := commonRatio m n x
    let δ := ρ 0 - ρ 1
    δ * (1-ρ 0) ≤ 0.52*h^3 ∧ δ ≤ h^3 + ρ 0 * ρ 1 * (ρ 1 - ρ 2) := by
  intro ρ δ
  obtain ⟨hs, hn', hm'⟩ := common_scale hn hnm hh₃
  have hpos := commonRatio_nonneg hnm hx
  have ha := commonRatio_antitone hnm hx
  have hr : 0 ≤ ρ 0 := hpos 0
  have hr' : ρ 0 < 1 := sub_pos.mp ((show 0 < 0.60*h by positivity).trans_le hd)
  have hstep := fun j hj => gap_step hn hnm hx hs hr'.le (j := j) hj
  let J := ⌈1/h^2⌉₊
  have hJ : 1 ≤ J*h^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hJ' : J < n := by
    have he : (J:ℝ)*h^2 < 1 + h^2 := by
      have hlt := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
        (show 0 ≤ 1/h^2 by positivity)) (show 0 < h^2 by positivity)
      rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at hlt
    have hlt : (J:ℝ) * h^3 < n * h^3 := by
      linarith only [mul_lt_mul_of_pos_right he hh, hn', hh', pow_le_pow_left₀ hh.le hh' 3]
    exact_mod_cast lt_of_mul_lt_mul_right hlt (by positivity)
  have hJ₀ : 0 < J := Nat.ceil_pos.mpr (by positivity)
  refine ⟨?_, ?_⟩
  · let C := 0.51*h^3/(1-ρ 0)
    have hC : 0 ≤ C := div_nonneg (by positivity) (sub_nonneg.mpr hr'.le)
    have he : C*(1-ρ 0) = 0.51*h^3 := div_mul_cancel₀ _ (sub_pos.mpr hr').ne'
    have hfix : 1.02*ρ 0*h^3 + ρ 0^2*C ≤ C := by
      linarith only [congrArg (fun x => x * (1+ρ 0)) he, mul_nonneg (sub_nonneg.mpr hr'.le)
        (pow_nonneg hh.le 3)]
    have hgeom : ∀ j ≤ J, ρ j - ρ (j+1) ≤ C + (ρ 0^2)^(J-j) := by
      intro j hj
      induction hj using Nat.decreasingInduction with
      | self =>
        rw [Nat.sub_self, pow_zero]
        have hl : ρ J ≤ ρ 0 := ha (Nat.zero_le _)
        linarith only [hl, hC, hr', show 0 ≤ ρ (J+1) from hpos _]
      | of_succ j hj ih =>
        have hm := hn.trans hnm
        have hj₀ : (j:ℝ) * h^2 < 1 :=
          (lt_div_iff₀ (by positivity)).mp ((Nat.lt_ceil).mp hj)
        have hj' : (j:ℝ)/m ≤ 1/80 := by
          rw [div_le_iff₀ (by positivity)]
          apply le_of_mul_le_mul_right _ (show 0 < h^3 by positivity)
          linarith only [mul_lt_mul_of_pos_right hj₀ hh, hm', hh']
        have hfactor : 0 < 1 - (j:ℝ)/m := by linarith
        have hcoef : ρ j ≤ (1-(j:ℝ)/m) * (1.02 * ρ 0) := by
          have hl : ρ j ≤ ρ 0 := ha (Nat.zero_le _)
          linarith only [hl, mul_le_mul_of_nonneg_right hj' hr, hr]
        have hmul : ρ j * ρ (j+1) ≤ ρ 0^2 := by
          rw [sq]
          exact mul_le_mul (ha (Nat.zero_le _)) (ha (Nat.zero_le _)) (hpos _) hr
        have hδ : 0 ≤ ρ (j+1) - ρ (j+2) := sub_nonneg.mpr (ha (Nat.le_succ _))
        have hnext : ρ j - ρ (j+1) ≤ 1.02*ρ 0*h^3 + ρ 0^2*(ρ (j+1)-ρ (j+2)) := by
          apply le_of_mul_le_mul_left _ hfactor
          refine (hstep j (lt_of_le_of_lt hj hJ')).trans ?_
          rw [mul_add (1-(j:ℝ)/m)]
          apply add_le_add
          · rw [← mul_assoc (1-(j:ℝ)/m)]
            exact mul_le_mul_of_nonneg_right hcoef (by positivity)
          · rw [mul_left_comm (1-(j:ℝ)/m)]
            exact mul_le_mul_of_nonneg_right hmul (mul_nonneg hfactor.le hδ)
        rw [show J-j = J-(j+1)+1 by omega, pow_succ']
        linarith only [hnext, hfix, mul_le_mul_of_nonneg_left ih (sq_nonneg (ρ 0))]
    have h₀ := hgeom 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at h₀
    have ht := geometric_tail hh hh' hr hd hJ
    change (ρ 0 ^ 2) ^ J ≤ _ at ht
    unfold δ
    linarith only [he, mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hr'.le),
      mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hr'.le), mul_nonneg hr (pow_nonneg hh.le 3)]
  · have h₀ := hstep 0 (lt_of_le_of_lt hJ₀ hJ')
    simp only [Nat.cast_zero, zero_div, sub_zero, one_mul, zero_add] at h₀
    exact h₀.trans (add_le_add (mul_le_of_le_one_left (pow_nonneg hh.le 3) hr'.le) le_rfl)

end CommonGap

section CommonCoefficients

open Real

/-- The first coefficient with one distinguished direction. -/
noncomputable def alphaStar (ρ : ℕ → ℝ) (w : ℝ) :=
  ρ 0 * (1 - w * ρ 1) / (1 - w * ρ 0)

/-- The second coefficient with one distinguished direction. -/
noncomputable def alphaTwo (ρ : ℕ → ℝ) (w : ℝ) :=
  ρ 0 * ρ 1 * (1 - w * ρ 2) / (1 - w * ρ 0)

variable {m n : ℕ} {x h X w : ℝ}

private lemma gap_initial (hn : 1 ≤ n) (hnm : n ≤ m)
    (hh : 0 < h) (hX : 0 ≤ X)
    (hx : x = (√m + √n)^2 + √m * √n * h^2 * X) :
    let ρ := commonRatio m n x
    (1-ρ 0)^2 = ρ 0 * (ρ 0 - ρ 1 + X*h^2 + 1/(√m*√n) + ρ 1/n) := by
  intro ρ
  have hm := hn.trans hnm
  have hx' : (√m + √n)^2 ≤ x := by rw [hx]; exact le_add_of_nonneg_right (by positivity)
  have h₀ := commonRatio_recurrence hnm hx' (show 0 < n from hn)
  have he : (x-m-n) / (√m * √n) = 2 + X*h^2 := by
    rw [div_eq_iff (by positivity), hx, add_sq, sq_sqrt (Nat.cast_nonneg _),
      sq_sqrt (Nat.cast_nonneg _)]
    ring
  simp only [he, Nat.cast_zero, mul_zero, zero_div, sub_zero, zero_add] at h₀
  unfold ρ
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [h₀]

/-- Bounds on the first decrement, including the lower bound on ρ₀
needed in the final averaging step. -/
theorem common_delta (hn : 1 ≤ n) (hnm : n ≤ m) (hh : 0 < h) (hh' : h ≤ 0.05)
    (hh₃ : h^3 = ((√m + √n)/(√m * √n))^2)
    (hX : 0 ≤ X) (hX' : X ≤ 1.6) (hx : x = (√m + √n)^2 + √m * √n * h^2 * X)
    (hscale : 0.60*h ≤ 1 - sharpRatio m n x) :
    let ρ := commonRatio m n x
    let δ := ρ 0 - ρ 1
    let d := 1 - ρ 0
    0.91 ≤ ρ 0 ∧ ρ 0 * δ ≤ d^2 ∧ δ ≤ 0.85*h*d ∧
      δ*d ≤ 0.52*h^3 ∧ δ ≤ h^3 + ρ 0 * ρ 1 * (ρ 1 - ρ 2) := by
  intro ρ δ d
  have hm := hn.trans hnm
  have hx' : (√m + √n)^2 ≤ x := by rw [hx]; exact le_add_of_nonneg_right (by positivity)
  have hr : 0 < ρ 0 := commonRatio_pos hnm hx' hn
  have hs : 0 ≤ ρ 1 := commonRatio_nonneg hnm hx' _
  have hsr : ρ 1 ≤ ρ 0 := commonRatio_decreasing hnm hx' _
  have hδ : 0 ≤ δ := sub_nonneg.mpr hsr
  have hd : 0.60*h ≤ d := by unfold d ρ; rwa [commonRatio_zero hn hnm x]
  have hd₀ : 0 < d := (show 0 < 0.60*h by positivity).trans_le hd
  have hr' : ρ 0 ≤ 1 := (sub_pos.mp hd₀).le
  obtain ⟨hg, hdiff⟩ := common_gap hn hnm hx' hh hh' hh₃ hd
  change δ*d ≤ 0.52*h^3 at hg
  have h₀ : d^2 = ρ 0 * (δ + X*h^2 + 1/(√m*√n) + ρ 1/n) :=
    gap_initial hn hnm hh hX hx
  have hsq : ρ 0 * δ ≤ d^2 := by
    rw [h₀]
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith only [mul_nonneg hX (sq_nonneg h), show 0 ≤ 1/(√m*√n) by positivity,
      show 0 ≤ ρ 1 / n by positivity]
  refine ⟨?_, hsq, ?_, hg, hdiff⟩
  · have hg' : δ ≤ (13/15)*h^2 := by
      apply le_of_mul_le_mul_right _ hh
      linarith only [hg, mul_le_mul_of_nonneg_left hd hδ]
    have hsum := (common_scale hn hnm hh₃).1
    have hbound : d^2 ≤ 2.6 * h^2 := by
      rw [h₀]
      refine (mul_le_of_le_one_left (by positivity) hr').trans ?_
      have hinv : 1/(√m*√n) + ρ 1/n ≤ h^3 := by
        rw [hsum, show 2/(√m*√n) = 2*(1/(√m*√n)) by ring]
        linarith only [div_le_div_of_nonneg_right (hsr.trans hr') (Nat.cast_nonneg n),
          show 0 ≤ 1/(m:ℝ) by positivity, show 0 ≤ 1/(√m*√n) by positivity]
      linarith only [hg', mul_le_mul_of_nonneg_right hX' (sq_nonneg h), hinv,
        mul_le_mul_of_nonneg_right hh' (sq_nonneg h), sq_nonneg h]
    change 0.91 ≤ ρ 0
    have hlow : d ≤ 0.09 := le_of_sq_le_sq
      (by linarith only [hbound, pow_le_pow_left₀ hh.le hh' 2]) (by norm_num)
    unfold d at hlow
    linarith
  · rcases le_total d (0.81*h) with hd' | hd'
    · have h₁ : d ≤ 0.85*h*ρ 0 := by
        have h₂ : 0.9595 ≤ ρ 0 := by unfold d at hd'; linarith
        linarith only [hd', mul_le_mul_of_nonneg_left h₂ hh.le, hh]
      apply le_of_mul_le_mul_left _ hr
      linarith only [hsq, mul_le_mul_of_nonneg_right h₁ hd₀.le]
    · apply le_of_mul_le_mul_right _ hd₀
      linarith only [hg, mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hd' 2) hh.le, pow_nonneg hh.le 3]

/-- The denominator in the first two coefficients stays positive for
every w in [0,1]. The tangent-line bound for the quadratic in z = w/B₀
uses δ ≤ h³ + ρ₀ρ₁δ₁. -/
private lemma coefficient_bounds {ρ : ℕ → ℝ}
    (hh : 0 < h) (hd : 0.60*h ≤ 1 - ρ 0)
    (hρ : 0.91 ≤ ρ 0) (h₁ : ρ 1 ≤ ρ 0) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hsq : ρ 0 * (ρ 0 - ρ 1) ≤ (1 - ρ 0)^2)
    (hδ : ρ 0 - ρ 1 ≤ 0.85*h*(1-ρ 0))
    (hgap : (ρ 0 - ρ 1)*(1-ρ 0) ≤ 0.52*h^3)
    (hnext : ρ 0 - ρ 1 ≤ h^3 + ρ 0 * ρ 1 * (ρ 1 - ρ 2)) :
    0 < 1 - w * ρ 0 ∧ 0.91 ≤ alphaStar ρ w ∧ alphaStar ρ w ≤ 1 ∧
      alphaStar ρ w - ρ 0 ≤ 0.85*h ∧ alphaStar ρ w ^ 2 - alphaTwo ρ w ≤ 1.68*h^2 := by
  let d := 1 - ρ 0
  let δ := ρ 0 - ρ 1
  have hd₀ : 0 < d := (show 0 < 0.60*h by positivity).trans_le hd
  have hδ₀ : 0 ≤ δ := sub_nonneg.mpr h₁
  have hr : 0 < ρ 0 := by linarith
  have hr' : ρ 0 ≤ 1 := (sub_pos.mp hd₀).le
  have hb : 0 < 1 - w * ρ 0 := hd₀.trans_le
    (sub_le_sub_left (mul_le_of_le_one_left hr.le hw') _)
  let z := w/(1-w*ρ 0)
  have hz : 0 ≤ z := div_nonneg hw hb.le
  have hzd : z*d ≤ 1 := by
    unfold z d
    rw [div_mul_eq_mul_div, div_le_one hb]
    linarith only [hw']
  have hratio (v : ℝ) : (1-w*v)/(1-w*ρ 0) = 1 + z*(ρ 0 - v) := by
    have hzw : z * (1-w*ρ 0) = w := div_mul_cancel₀ _ hb.ne'
    rw [div_eq_iff hb.ne', add_mul, mul_right_comm z, hzw]
    ring
  have he : alphaStar ρ w = ρ 0 * (1 + z*δ) := by rw [alphaStar, mul_div_assoc, hratio]
  have he₂ : alphaTwo ρ w = ρ 0 * ρ 1 * (1 + z*(δ + (ρ 1 - ρ 2))) := by
    unfold δ
    rw [alphaTwo, mul_div_assoc, hratio, sub_add_sub_cancel]
  have hu : z*δ ≤ 0.85*h := by
    change δ ≤ 0.85*h*d at hδ
    linarith only [mul_le_mul_of_nonneg_left hδ hz,
      mul_le_mul_of_nonneg_left hzd (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.85) hh.le)]
  have hc : ρ 0*δ * (1+z*ρ 0) ≤ d := by
    calc
      _ ≤ d^2 * (1+z*ρ 0) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ d := by
        have ht := mul_le_mul_of_nonneg_right hzd (show 0 ≤ d*ρ 0 by positivity)
        unfold d at *
        linarith only [ht]
  refine ⟨hb, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact hρ.trans (le_mul_of_one_le_right hr.le (le_add_of_nonneg_right (by positivity)))
  · rw [he]
    have h := mul_le_mul_of_nonneg_left hsq hz
    have h' := mul_le_mul_of_nonneg_right hzd hd₀.le
    unfold d at h'
    unfold δ
    linarith only [h, h']
  · rw [he]
    linarith only [hu, mul_le_of_le_one_left (mul_nonneg hz hδ₀) hr']
  · have ht : alphaStar ρ w ^ 2 - alphaTwo ρ w ≤ (1-d*z)*(ρ 0*δ) + z*h^3 := by
      rw [he, he₂]
      have hres := mul_le_mul_of_nonneg_left hc (mul_nonneg hz hδ₀)
      unfold d δ at hres ⊢
      linarith only [hres, mul_le_mul_of_nonneg_left hnext hz]
    refine ht.trans ?_
    have h₀ : ρ 0 * δ * d ≤ h^3 := by
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (mul_nonneg hδ₀ hd₀.le) hr').trans
        (hgap.trans (by linarith only [pow_nonneg hh.le 3]))
    apply le_of_mul_le_mul_right _ hd₀
    have hz' : 0 ≤ 1-d*z := sub_nonneg.mpr (by rwa [mul_comm])
    change 0.60*h ≤ d at hd
    linarith only [mul_le_mul_of_nonneg_left h₀ hz', mul_le_mul_of_nonneg_left hd (sq_nonneg h),
      pow_nonneg hh.le 3]

theorem common_coefficients (hn : 1 ≤ n) (hnm : n ≤ m) (hh : 0 < h) (hh' : h ≤ 0.05)
    (hh₃ : h^3 = ((√m + √n)/(√m * √n))^2)
    (hX : 0 ≤ X) (hX' : X ≤ 1.6) (hx : x = (√m + √n)^2 + √m * √n * h^2 * X)
    (hscale : 0.60*h ≤ 1 - sharpRatio m n x) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    let ρ := commonRatio m n x
    0 < 1 - w * ρ 0 ∧ 0.91 ≤ alphaStar ρ w ∧ alphaStar ρ w ≤ 1 ∧
      alphaStar ρ w - ρ 0 ≤ 0.85*h ∧ alphaStar ρ w ^ 2 - alphaTwo ρ w ≤ 1.68*h^2 := by
  have hx' : (√m + √n)^2 ≤ x := by rw [hx]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨hρ, hsq, hδ, hgap, hnext⟩ := common_delta hn hnm hh hh' hh₃ hX hX' hx hscale
  rw [← commonRatio_zero hn hnm x] at hscale
  exact coefficient_bounds hh hscale hρ (commonRatio_decreasing hnm hx' 0)
    hw hw' hsq hδ hgap hnext

end CommonCoefficients

section CommonExpansion

open Polynomial Finset Real

variable {ι : Type*} {m n j : ℕ} {x w : ℝ}

/-- The two conventions for the Laguerre polynomial differ by the factor
accounting for the additional zero roots. -/
theorem evolve_swap (hnm : n ≤ m) :
    evolve n (X^m) = X^(m-n) * evolve m (X^n) := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero => simp
  | one =>
    cases m with
    | zero => omega
    | succ m =>
      rw [laguerre_recurrence 0 m, laguerre_recurrence m 0]
      simp
      ring
  | more n h₀ h₁ =>
    obtain _ | _ | m := m
    · omega
    · omega
    have h : n ≤ m := by omega
    rw [laguerre_recurrence (n+1) (m+1), laguerre_recurrence (m+1) (n+1),
      h₁ (m := m+1) (Nat.succ_le_succ h), Nat.add_sub_cancel, Nat.add_sub_cancel, h₀ h]
    simp only [Nat.add_sub_add_right]
    ring

lemma evolve_smul (k : ℕ) (c : ℝ) (p : Polynomial ℝ) :
    evolve k (c • p) = c • evolve k p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evolve_succ, ih, map_smul, ← smul_sub, ← evolve_succ]

lemma weightedSteps_one (S : Finset ι) (p : Polynomial ℝ) :
    weightedSteps S (fun _ => 1) p = evolve S.card p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [weightedSteps_insert hi, card_insert_of_notMem hi, ih, one_smul, evolve_succ]

/-- Expand the operators about unit parameters, retaining the distinguished
direction in the initial polynomial. -/
lemma weightedSteps_perturb (S : Finset ι) (v : ι → ℝ) (p : Polynomial ℝ) :
    weightedSteps S (fun i => 1 + v i) p =
      ∑ J ∈ S.powerset, (∏ i ∈ J, -v i) • evolve (S.card-J.card) (derivative^[J.card] p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [weightedSteps_insert hi, ih, map_sum, Finset.smul_sum, ← sum_sub_distrib,
      sum_powerset_insert hi, ← sum_add_distrib]
    refine sum_congr rfl fun J hJ => ?_
    have h := mem_powerset.mp hJ
    have hn := notMem_mono h hi
    rw [card_insert_of_notMem hi, card_insert_of_notMem hn, Nat.add_sub_add_right,
      show S.card + 1 - J.card = S.card-J.card + 1 by have := card_le_card h; omega,
      evolve_succ, prod_insert hn, Function.iterate_succ_apply', evolve_derivative, map_smul,
      add_smul, one_smul, neg_mul, neg_smul, mul_smul, smul_sub]
    abel

/-- Start with the single distinguished eigenvalue 1+kw. -/
noncomputable def commonSeed (m n : ℕ) (w : ℝ) : Polynomial ℝ :=
  X^m - (1 + √((n:ℝ)/m) * w) • derivative (X^m)

/-- The coefficient of a product of j of the perturbations. -/
noncomputable def commonCoeff (m n : ℕ) (x w : ℝ) (j : ℕ) : ℝ :=
  √((n:ℝ)/m)^j * (m.descFactorial j : ℝ) * x^(m-n) *
    (evolve (m-j) (X^(n-j))).eval x * (1-w*commonRatio m n x j)

private lemma seed_term (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x) (w : ℝ) (hj : j < n) :
    √((n:ℝ)/m)^j *
      (evolve (n-1-j) (derivative^[j] (commonSeed m n w))).eval x = commonCoeff m n x w j := by
  let k := √((n:ℝ)/m)
  have hmn := (Nat.sub_le_sub_right hnm j)
  have hx' (l : ℕ) : (√(m-l:ℕ)+√(n-l:ℕ))^2 ≤ x :=
    le_trans (by gcongr <;> omega) hx
  have hq := (evolve_X_pow_bounds (show 1 ≤ n-j by omega) hmn le_rfl (hx' j)).1
  have he : n-1-j + 1 = n-j := by omega
  have hd : (derivative^[j] (commonSeed m n w)) =
      (m.descFactorial j : ℝ) •
        (X^(m-j) - (1 + k*w) • derivative (X^(m-j))) := by
    rw [commonSeed, iterate_derivative_sub, iterate_derivative_smul,
      ← Function.iterate_succ_apply (derivative (R := ℝ)), Function.iterate_succ_apply',
      iterate_derivative_X_pow_eq_C_mul, ← smul_eq_C_mul, derivative_smul, smul_sub]
    exact congrArg (_ - ·) (smul_comm _ _ _)
  have hterm :
      evolve (n-1-j) (X^(m-j) - (1 + k*w) • derivative (X^(m-j))) =
        evolve (n-j) (X^(m-j)) - (k*w) • evolve (n-1-j) (derivative (X^(m-j))) := by
    rw [evolve_sub, evolve_smul, add_smul, one_smul, ← sub_sub, evolve_derivative,
      ← evolve_succ, he]
  have hshift : (m-j)-(n-j) = m-n := by omega
  have hshift' : m-(j+1)-(n-(j+1)) = m-n := by omega
  rw [hd, evolve_smul, hterm, derivative_X_pow, ← smul_eq_C_mul, evolve_smul,
    show n-1-j = n-(j+1) by omega, Nat.sub_sub, evolve_swap hmn, hshift,
    evolve_swap (Nat.sub_le_sub_right hnm (j+1)), hshift']
  simp only [smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_pow, eval_X,
    commonCoeff, commonRatio, if_pos hj]
  unfold k
  field_simp

/-- Expand the common polynomial in the perturbations of the remaining
eigenvalues. The index set S omits the distinguished direction. -/
theorem common_expansion (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x)
    (S : Finset ι) (hS : S.card + 1 = n) (w : ℝ) (v : ι → ℝ) :
    (weightedSteps S (fun i => 1 + √((n:ℝ)/m)*v i) (commonSeed m n w)).eval x =
      ∑ J ∈ S.powerset, (∏ i ∈ J, -v i) * commonCoeff m n x w J.card := by
  rw [weightedSteps_perturb S (fun i => √((n:ℝ)/m)*v i), eval_finsetSum]
  refine sum_congr rfl fun J hJ => ?_
  have hj : J.card < n := by have := card_le_card (mem_powerset.mp hJ); omega
  rw [← seed_term hnm hx w hj, smul_eq_C_mul, eval_mul, eval_C,
    show S.card = n-1 by omega]
  simp only [← mul_neg, prod_mul_distrib, prod_const]
  ring

noncomputable def commonLine (m n : ℕ) (x w : ℝ) (S : Finset ι) (v : ι → ℝ) :=
  weightedLine S (fun _ => 1) (fun i => √((n:ℝ)/m)*v i) (commonSeed m n w) x

theorem eval_commonLine (m n : ℕ) (x w : ℝ) (S : Finset ι) (v : ι → ℝ) (t : ℝ) :
    (commonLine m n x w S v).eval t =
      (weightedSteps S (fun i => 1 + √((n:ℝ)/m)*(t*v i)) (commonSeed m n w)).eval x := by
  simp only [commonLine, eval_weightedLine, mul_left_comm t]

theorem commonLine_expansion (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x)
    (S : Finset ι) (hS : S.card + 1 = n) (w : ℝ) (v : ι → ℝ) :
    commonLine m n x w S v =
      ∑ J ∈ S.powerset, C ((∏ i ∈ J, -v i) * commonCoeff m n x w J.card) * X^J.card := by
  apply Polynomial.funext
  intro t
  rw [eval_commonLine, common_expansion hnm hx S hS, eval_finsetSum]
  refine sum_congr rfl fun J hJ => ?_
  simp only [← mul_neg, prod_mul_distrib, prod_const, eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem commonLine_coeff (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x)
    (S : Finset ι) (hS : S.card + 1 = n) (w : ℝ) (v : ι → ℝ) (j : ℕ) :
    (commonLine m n x w S v).coeff j =
      (∑ J ∈ S.powersetCard j, ∏ i ∈ J, -v i) * commonCoeff m n x w j := by
  rw [commonLine_expansion hnm hx S hS, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [← sum_filter, sum_mul]
  have he : S.powerset.filter (fun J => j = J.card) = S.powersetCard j := by
    ext J
    simp [mem_powersetCard, eq_comm]
  rw [he]
  refine sum_congr rfl fun J hJ => ?_
  rw [(mem_powersetCard.mp hJ).2]

theorem commonCoeff_zero (m n : ℕ) (x w : ℝ) :
    commonCoeff m n x w 0 = x^(m-n) * (evolve m (X^n)).eval x *
      (1-w*commonRatio m n x 0) := by simp [commonCoeff]

theorem commonCoeff_pos (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x) (hw : 0 ≤ w)
    (hb : 0 < 1-w*commonRatio m n x 0) (hj : j < n) :
    0 < commonCoeff m n x w j := by
  have hn := Nat.zero_lt_of_lt hj
  have hm := hn.trans_le hnm
  have hx₀ := (show 0 < (√m+√n)^2 by positivity).trans_le hx
  have hq := (evolve_X_pow_bounds (show 1 ≤ n-j by omega) (Nat.sub_le_sub_right hnm j)
    le_rfl (le_trans (by gcongr <;> omega) hx)).1
  have hfac := Nat.descFactorial_pos.mpr (hj.le.trans hnm)
  have ht : 0 < 1 - w * commonRatio m n x j :=
    hb.trans_le (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (commonRatio_antitone hnm hx (Nat.zero_le _)) hw) _)
  unfold commonCoeff
  positivity

private lemma coeff_step (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x) (hj : j < n) :
    let c (j : ℕ) := √((n:ℝ)/m)^j * (m.descFactorial j : ℝ) * x^(m-n) *
      (evolve (m-j) (X^(n-j))).eval x
    c (j+1) = c j * commonRatio m n x j := by
  intro c
  have hq := (evolve_X_pow_bounds (show 1 ≤ n-j by omega) (Nat.sub_le_sub_right hnm j)
    le_rfl (le_trans (by gcongr <;> omega) hx)).1
  unfold c
  rw [commonRatio, if_pos hj, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
  field_simp

theorem commonCoeff_first_two (hn : 2 ≤ n) (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x)
    (hb : 0 < 1-w*commonRatio m n x 0) :
    let ρ := commonRatio m n x
    let c := commonCoeff m n x w
    c 1 = c 0 * alphaStar ρ w ∧ c 2 = c 0 * alphaTwo ρ w := by
  intro ρ c
  have h₁ := coeff_step hnm hx (show 0 < n by omega)
  have h₂ := coeff_step hnm hx (show 1 < n by omega)
  dsimp only at h₁ h₂
  unfold c ρ commonCoeff alphaStar alphaTwo
  rw [h₂, h₁]
  constructor <;> rw [← mul_div_assoc, eq_div_iff hb.ne'] <;> ring

end CommonExpansion

section CommonRoots

open Polynomial Finset Real

variable {ι : Type*} {m n : ℕ} {x w : ℝ} {S : Finset ι}

private lemma insert_zeros [DecidableEq ι] {T : Finset ι} (ht : T ⊆ S) {c : ι → ℝ}
    (h₁ : ∀ i ∈ T, c i = 1) (h₀ : ∀ i ∈ S, i ∉ T → c i = 0) (p : Polynomial ℝ) :
    weightedSteps S c p = weightedSteps T (fun _ => 1) p := by
  have h : weightedSteps (S \ T) c (weightedSteps T c p) = weightedSteps T c p := by
    rw [weightedSteps_congr (d := fun _ => 0) (fun i hi =>
      h₀ i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)]
    generalize S \ T = U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U hi ih => simp [weightedSteps_insert hi, ih]
  rw [← sdiff_union_of_subset ht, weightedSteps_union disjoint_sdiff_self_left, h]
  exact weightedSteps_congr h₁ _

theorem commonLine_zero (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x) (hS : S.card+1 = n)
    (w : ℝ) (v : ι → ℝ) :
    (commonLine m n x w S v).eval 0 = commonCoeff m n x w 0 := by
  rw [← coeff_zero_eq_eval_zero, commonLine_coeff hnm hx S hS]
  simp

variable (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x) (hS : S.card+1 = n)
  (hw : 0 ≤ w) (hb : 0 < 1-w*commonRatio m n x 0)

include hnm hx hS hw hb

theorem commonLine_pos_nonpos {v : ι → ℝ} (hv : ∀ i ∈ S, 0 ≤ v i) {t : ℝ} (ht : t ≤ 0) :
    0 < (commonLine m n x w S v).eval t := by
  rw [eval_commonLine, common_expansion hnm hx S hS]
  refine sum_pos' (fun J hJ => ?_) ⟨∅, empty_mem_powerset _, ?_⟩
  · have hj : J.card < n := by have := card_le_card (mem_powerset.mp hJ); omega
    exact mul_nonneg (prod_nonneg fun i hi => neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg ht (hv i (mem_powerset.mp hJ hi))))
      (commonCoeff_pos hnm hx hw hb hj).le
  · rw [prod_empty, one_mul]
    exact commonCoeff_pos hnm hx hw hb (by simp; omega)

/-- A subset of the fixed factors is obtained by setting the other
parameters to zero. Positivity follows from the same expansion. -/
private lemma common_subproduct {T : Finset ι} (ht : T ⊆ S) :
    0 < (weightedSteps T (fun _ => 1) (commonSeed m n w)).eval x := by
  classical
  let k := √((n:ℝ)/m)
  have hn : 0 < n := by omega
  have hm := hn.trans_le hnm
  have hk : 0 < k := by unfold k; positivity
  let v := fun i => if i ∈ T then (0:ℝ) else k⁻¹
  have hv : ∀ i ∈ S, 0 ≤ v i := by intro i _; unfold v; split <;> positivity
  have h := commonLine_pos_nonpos hnm hx hS hw hb hv (t := -1) (by norm_num)
  rw [eval_commonLine, insert_zeros ht] at h
  · exact h
  · intro i hi
    simp [v, hi]
  · intro i _ hi
    change 1 + k * (-1 * v i) = 0
    simp [v, hi, hk.ne']

theorem commonLine_splits {v : ι → ℝ} (hv : ∀ i ∈ S, 0 ≤ v i) :
    (commonLine m n x w S v).Splits := by
  have h₀ := common_subproduct hnm hx hS hw hb (empty_subset S)
  rw [weightedSteps_empty] at h₀
  have hp : commonSeed m n w ≠ 0 := by intro h; simp [h] at h₀
  have hs : (commonSeed m n w).Splits := by
    have h := weightedSteps_splits ({()} : Finset Unit)
      (fun _ => 1 + √((n:ℝ)/m) * w) (Splits.X_pow (R := ℝ) m) (by simp)
    rwa [show ({()} : Finset Unit) = insert () ∅ from rfl,
      weightedSteps_insert (notMem_empty _), weightedSteps_empty] at h
  exact weightedLine_splits _ _ _ hs hp (fun i hi => mul_nonneg (sqrt_nonneg _) (hv i hi))
    (fun T ht => (common_subproduct hnm hx hS hw hb ht).ne')

/-- The common polynomial in a nonnegative direction is a product of
linear terms. Its first two coefficients give the two power sums. -/
theorem common_roots (hn : 2 ≤ n) {v : ι → ℝ} (hv : ∀ i ∈ S, 0 ≤ v i) :
    let ρ := commonRatio m n x
    ∃ (l : ℕ) (θ : Fin l → ℝ), (∀ i, 0 < θ i) ∧
      (∀ t, (commonLine m n x w S v).eval t =
        commonCoeff m n x w 0 * ∏ i, (1 - t * θ i)) ∧
      (∑ i, θ i) = alphaStar ρ w * ∑ i ∈ S, v i ∧
      (∑ i, θ i ^ 2) = (alphaStar ρ w ^ 2 - alphaTwo ρ w) * (∑ i ∈ S, v i)^2 +
        alphaTwo ρ w * ∑ i ∈ S, v i ^ 2 := by
  intro ρ
  obtain ⟨l, θ, hθ, hprod, hc⟩ := positive_factors (commonLine_splits hnm hx hS hw hb hv)
    (fun _ ht => commonLine_pos_nonpos hnm hx hS hw hb hv ht)
  simp_rw [commonLine_zero hnm hx hS w v] at hprod hc
  refine ⟨l, θ, hθ, hprod, ?_⟩
  obtain ⟨h₁, h₂⟩ := commonCoeff_first_two hn hnm hx hb
  have hpos := commonCoeff_pos hnm hx hw hb (show 0 < n by omega)
  have hcoef (j : ℕ) : elemCoeff S v j * commonCoeff m n x w j =
      commonCoeff m n x w 0 * elemCoeff univ θ j :=
    (commonLine_coeff hnm hx S hS w v j).symm.trans (hc j)
  have hfirst : (∑ i, θ i) = alphaStar ρ w * ∑ i ∈ S, v i := by
    have h := hcoef 1
    rw [elemCoeff_one, elemCoeff_one, h₁] at h
    apply mul_left_cancel₀ hpos.ne'
    unfold ρ
    linarith only [h]
  refine ⟨hfirst, ?_⟩
  have hsecond : elemCoeff univ θ 2 = alphaTwo ρ w * elemCoeff S v 2 := by
    have h := hcoef 2
    rw [h₂] at h
    apply mul_left_cancel₀ hpos.ne'
    unfold ρ
    linarith only [h]
  have ht := elemCoeff_two univ θ
  rw [hfirst, hsecond] at ht
  linarith only [ht, congrArg (fun a => alphaTwo ρ w * a) (elemCoeff_two S v)]

end CommonRoots

section CommonLogs

open Finset Polynomial Real Set

/-- Bound the fourth and higher terms of the logarithm on the interval
used for the positive perturbation. -/
private lemma log_sub_near {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.296) :
    -x - 0.631*x^2 ≤ log (1-x) := by
  let f := fun t : ℝ => log (1-t) + t + t^2/2 + t^3/3 + 0.36*t^4
  have hmono : MonotoneOn f (Set.Icc 0 0.296) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => t^3 * (1.44 - 1/(1-t))) ?_ ?_ ?_
    · intro t ht
      have ht' : 0 < 1-t := by linarith only [ht.2]
      unfold f
      fun_prop (disch := positivity)
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : 0 < 1-t := by linarith only [ht.2]
      apply HasDerivAt.hasDerivWithinAt
      have h := ((((((hasDerivAt_id' t).const_sub 1).log ht'.ne').add (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 4 t).const_mul 0.36)
      convert! h using 1
      norm_num
      field_simp
      ring
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_nonneg (pow_nonneg ht.1.le _) (sub_nonneg.mpr
        ((div_le_iff₀ (by linarith only [ht.2])).mpr (by linarith only [ht.2])))
  have h := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx,hx'⟩ hx
  simp only [f, sub_zero, log_one, zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0), zero_pow (by decide : (4:ℕ) ≠ 0)] at h
  linarith only [h, sq_nonneg x, mul_le_mul_of_nonneg_right hx' (sq_nonneg x),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hx' 2) (sq_nonneg x)]

private lemma log_add_lower {x : ℝ} (hx : 0 ≤ x) : x - x^2/2 ≤ log (1+x) := by
  have hm : MonotoneOn (fun t => log (1+t) - t + t^2/2) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f' := fun t => t^2/(1+t)) ?_ ?_ ?_
    · intro t ht
      have ht' : 0 ≤ t := ht
      fun_prop (disch := positivity)
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      apply HasDerivAt.hasDerivWithinAt
      convert! ((((hasDerivAt_id' t).const_add 1).log (by positivity)).sub
        (hasDerivAt_id' t)).add ((hasDerivAt_pow 2 t).div_const 2) using 1
      norm_num
      field_simp
      ring
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      positivity
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp at h
  linarith

variable {ι : Type*} {m n : ℕ} {x w h L : ℝ} {S : Finset ι}

lemma root_squares {l : ℕ} {θ : Fin l → ℝ} {v : ι → ℝ} {a b : ℝ}
    (hv : ∀ i ∈ S, 0 ≤ v i) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : a^2 - b ≤ 1.68*h^2)
    (ht : (∑ i, θ i ^ 2) = (a^2-b) * (∑ i ∈ S, v i)^2 + b * ∑ i ∈ S, v i ^ 2) :
    (∑ i, θ i ^ 2) ≤ 1.68*h^2 * (∑ i ∈ S, v i)^2 + ∑ i ∈ S, v i^2 := by
  have hs : (∑ i ∈ S, v i^2) ≤ (∑ i ∈ S, v i)^2 := by
    rw [sq, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum hv hi) (hv i hi)
  have hpos := sum_nonneg (s := S) fun i _ => sq_nonneg (v i)
  linarith only [ht, mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_right (pow_le_one₀ ha ha' (n := 2)) hpos,
    mul_nonneg (sq_nonneg h) hpos]

lemma common_small_squares {v : ι → ℝ} (hv : ∀ i ∈ S, 0 ≤ v i)
    (hL : 0 ≤ L) (hh : 0 < h) (hh' : h ≤ 0.05)
    (hdim : 1 ≤ n*h^3) (hs : ∑ i ∈ S, v i ≤ 2.01*√L)
    (hs₂ : ∑ i ∈ S, v i ^ 2 ≤ 4.2*L / n) :
    1.68*h^2 * (∑ i ∈ S, v i)^2 + ∑ i ∈ S, v i^2 ≤ 7*L*h^2 := by
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hdim) (pow_nonneg hh.le 3)
  have h₂ : 4.2*L / n ≤ 4.2*L*h^3 := by
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hdim hL]
  have h₁ := pow_le_pow_left₀ (sum_nonneg hv) hs 2
  rw [mul_pow, sq_sqrt hL] at h₁
  linarith only [hs₂, h₂, mul_le_mul_of_nonneg_left h₁ (sq_nonneg h),
    mul_le_mul_of_nonneg_left hh' (mul_nonneg hL (sq_nonneg h)),
    mul_nonneg hL (sq_nonneg h)]

variable (hn : 2 ≤ n) (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x) (hS : S.card+1 = n)
  (hw : 0 ≤ w) (hb : 0 < 1-w*commonRatio m n x 0)
  (ha : 0 ≤ alphaStar (commonRatio m n x) w) (ha' : alphaStar (commonRatio m n x) w ≤ 1)
  (hd : alphaStar (commonRatio m n x) w ^ 2 - alphaTwo (commonRatio m n x) w ≤ 1.68*h^2)

include hn hnm hx hS hw hb ha ha' hd

/-- A positive perturbation remains strictly below the crossing and
its logarithmic loss is controlled by the first two moments. -/
theorem common_positive {v : ι → ℝ} (hv : ∀ i ∈ S, 0 ≤ v i)
    (hL : 0 ≤ L) (hL' : L ≤ 5) (hh : 0 < h) (hh' : h ≤ 0.05)
    (hdim : 1 ≤ n*h^3) (hs : ∑ i ∈ S, v i ≤ 2.01*√L)
    (hs₂ : ∑ i ∈ S, v i ^ 2 ≤ 4.2*L / n) :
    let P := commonLine m n x w S v
    let a := alphaStar (commonRatio m n x) w
    0 < P.eval 1 ∧
    -a * (∑ i ∈ S, v i) - 4.42*L*h^2 ≤ log (P.eval 1 / commonCoeff m n x w 0) ∧
    log (P.eval 1 / commonCoeff m n x w 0) ≤ -a * (∑ i ∈ S, v i) := by
  intro P a
  obtain ⟨l, θ, ht, hp, hsum, hsq⟩ := common_roots hnm hx hS hw hb hn hv
  have h₂ := (root_squares hv ha ha' hd hsq).trans (common_small_squares hv hL hh hh' hdim hs hs₂)
  have hsmall (i : Fin l) : θ i ≤ 0.296 := by
    have h₁ : θ i ^ 2 ≤ ∑ j, θ j ^ 2 :=
      single_le_sum (fun j _ => sq_nonneg (θ j)) (mem_univ i)
    refine le_of_sq_le_sq (h₁.trans (h₂.trans ?_)) (by norm_num)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hL' (by norm_num : (0:ℝ) ≤ 7))
      (pow_le_pow_left₀ hh.le hh' 2) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have hg (i : Fin l) : 0 < 1 - θ i := by linarith only [hsmall i]
  have hc := commonCoeff_pos hnm hx hw hb (show 0 < n by omega)
  unfold P a
  simp only [hp 1, one_mul, mul_div_cancel_left₀ _ hc.ne', log_prod (fun i _ => (hg i).ne')]
  refine ⟨mul_pos hc (prod_pos (fun i _ => hg i)), ?_, ?_⟩
  · have hsum' := sum_le_sum (s := univ) (fun i _ => log_sub_near (ht i).le (hsmall i))
    rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum, hsum] at hsum'
    linarith only [hsum', h₂, mul_nonneg hL (sq_nonneg h)]
  · have hsum' := sum_le_sum (s := univ) (fun i _ => log_le_sub_one_of_pos (hg i))
    rw [sum_sub_distrib, sum_sub_distrib, hsum] at hsum'
    linarith only [hsum']

/-- The opposite perturbation has a lower bound without any smallness
assumption on the sum of its entries. -/
theorem common_negative {v : ι → ℝ} (hv : ∀ i ∈ S, 0 ≤ v i) :
    let P := commonLine m n x w S v
    let a := alphaStar (commonRatio m n x) w
    a * (∑ i ∈ S, v i) - 0.84*h^2*(∑ i ∈ S, v i)^2 - (∑ i ∈ S, v i^2)/2 ≤
      log (P.eval (-1) / commonCoeff m n x w 0) := by
  intro P a
  obtain ⟨l, θ, ht, hp, hsum, hsq⟩ := common_roots hnm hx hS hw hb hn hv
  have h₂ := root_squares hv ha ha' hd hsq
  have hc := commonCoeff_pos hnm hx hw hb (show 0 < n by omega)
  have hg (i : Fin l) : 0 < 1 + θ i := add_pos one_pos (ht i)
  unfold P a
  simp only [hp (-1), neg_one_mul, sub_neg_eq_add, mul_div_cancel_left₀ _ hc.ne',
    log_prod (fun i _ => (hg i).ne')]
  have hs' := sum_le_sum (s := univ) (fun i _ => log_add_lower (ht i).le)
  rw [sum_sub_distrib, ← sum_div, hsum] at hs'
  linarith only [hs', h₂]

end CommonLogs

section CommonBound

open Polynomial Finset Real

variable {ι : Type*} {S : Finset ι} {m n : ℕ} {x w h L ξ : ℝ}

lemma commonSeed_splits (m n : ℕ) (w : ℝ) : (commonSeed m n w).Splits :=
  step_splits (Splits.X_pow _) _

theorem common_base (hn : 2 ≤ n) (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x)
    (hS : S.card + 1 = n) (hw : 0 ≤ w) (hb : 0 < 1-w*commonRatio m n x 0) :
    Above (weightedSteps S (fun _ => 1) (commonSeed m n w)) x := by
  have hpos := commonLine_zero hnm hx hS w (fun _ => 0)
  rw [eval_commonLine] at hpos
  simp only [mul_zero, add_zero] at hpos
  have h₀ := hpos.trans_gt (commonCoeff_pos hnm hx hw hb (show 0 < n by omega))
  have hpoly : Above (weightedSteps S (fun _ => 1) (X^m)) x := by
    intro y hy
    rw [weightedSteps_one, evolve_swap (show S.card ≤ m by omega), eval_mul, eval_pow, eval_X]
    have hxx : (√m + √S.card)^2 ≤ y := le_trans (by gcongr; omega) (hx.trans hy)
    exact mul_pos (pow_pos ((show 0 < (√m + √n)^2 by
        have : 0 < n := by omega
        positivity).trans_le (hx.trans hy)) _)
      (evolve_X_pow_bounds (by omega) (by omega) le_rfl hxx).1
  rw [commonSeed, weightedSteps_sub, weightedSteps_smul, ← derivative_weightedSteps] at h₀ ⊢
  exact hpoly.add_step (weightedSteps_splits _ _ (Splits.X_pow _) (by simp)) (by positivity) h₀

variable (hn : 2 ≤ n) (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x) (hS : S.card+1 = n)
  (hw : 0 ≤ w) (hb : 0 < 1-w*commonRatio m n x 0)
  (ha : 0 ≤ alphaStar (commonRatio m n x) w) (ha' : alphaStar (commonRatio m n x) w ≤ 1)
  (hd : alphaStar (commonRatio m n x) w ^ 2 - alphaTwo (commonRatio m n x) w ≤ 1.68*h^2)
  {f : ι → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i)
  (hL : 0 ≤ L) (hL' : L ≤ 5) (hh : 0 < h) (hh' : h ≤ 0.05)
  (hdim : 1 ≤ n*h^3) (hs : ∑ i ∈ S, f i ≤ 2.01*√L)
  (hs₂ : ∑ i ∈ S, f i ^ 2 ≤ 4.2*L / n)

include hn hnm hx hS hw hb ha ha' hd hf hL hL' hh hh' hdim hs hs₂

/-- The positive perturbation stays above all roots throughout the box
from the unperturbed spectrum to the positive endpoint. -/
theorem common_positive_box :
    Above (weightedSteps S (fun i => 1 + √((n:ℝ)/m)*f i) (commonSeed m n w)) x := by
  have hn₀ : 0 < n := by omega
  have hm := hn₀.trans_le hnm
  let k := √((n:ℝ)/m)
  have hk : 0 < k := by unfold k; positivity
  classical
  refine above_box (commonSeed_splits m n w) (fun i _ => zero_le_one)
    (fun i hi => le_add_of_nonneg_right (mul_nonneg hk.le (hf i hi)))
    (common_base hn hnm hx hS hw hb) ?_
  intro a h
  let u := fun i => (a i - 1)/k
  have hu (i : ι) (hi : i ∈ S) : 0 ≤ u i := div_nonneg (sub_nonneg.mpr (h i hi).1) hk.le
  have hle (i : ι) (hi : i ∈ S) : u i ≤ f i := by
    rw [show u i = _ from rfl, div_le_iff₀ hk]
    linarith only [(h i hi).2]
  have hsp := (sum_le_sum hle).trans hs
  have hsp₂ := (sum_le_sum fun i hi => pow_le_pow_left₀ (hu i hi) (hle i hi) 2).trans hs₂
  have hp := (common_positive hn hnm hx hS hw hb ha ha' hd hu hL hL' hh hh' hdim hsp hsp₂).1
  have he : (fun i => 1 + k * (1 * u i)) = a := by
    funext i
    unfold u
    rw [one_mul, mul_div_cancel₀ _ hk.ne']
    ring
  rw [eval_commonLine] at hp
  unfold k at he
  rwa [he] at hp

/-- Combine positive and negative perturbations by monotonicity of the
relative increase under a downward parameter change. -/
theorem common_signed {g : ι → ℝ} (hg : ∀ i ∈ S, 0 ≤ g i) (hg' : ∀ i ∈ S, g i ≤ 1/2) :
    let a := alphaStar (commonRatio m n x) w
    let P := weightedSteps S (fun i => 1 + √((n:ℝ)/m) * (f i - g i)) (commonSeed m n w)
    Above P x ∧
      -a * ((∑ i ∈ S, f i) - ∑ i ∈ S, g i) - (∑ i ∈ S, g i^2)/2 -
        h^2 * (4.42*L + 0.84*(∑ i ∈ S, g i)^2) ≤
        log (P.eval x / commonCoeff m n x w 0) := by
  classical
  intro a P
  let k := √((n:ℝ)/m)
  let Q := commonSeed m n w
  let c := fun _ : ι => (1:ℝ)
  let d := fun i => 1 + k * f i
  let v := fun i => k * g i
  let evalAt := fun b => (weightedSteps S b Q).eval x
  have hk : 0 ≤ k := sqrt_nonneg _
  have hm : 0 < m := by omega
  have hk' : k ≤ 1 := sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hnm))
  have hv (i : ι) (hi : i ∈ S) : 0 ≤ v i := mul_nonneg hk (hg i hi)
  have hvc (i : ι) (hi : i ∈ S) : v i ≤ c i :=
    (mul_le_of_le_one_left (hg i hi) hk').trans ((hg' i hi).trans (by norm_num [c]))
  have hcd (i : ι) (hi : i ∈ S) : c i ≤ d i :=
    le_add_of_nonneg_right (mul_nonneg hk (hf i hi))
  have hp := common_positive_box hn hnm hx hS hw hb ha ha' hd hf hL hL' hh hh' hdim hs hs₂
  have hp₀ := commonSeed_splits m n w
  have hP : P = weightedSteps S (fun i => d i - v i) Q := by
    unfold P d v k Q
    simp only [mul_sub, ← add_sub_assoc]
  have hr := parameter_drop_compare hp₀ hv hvc hcd hp
  have hpos : Above P x := by
    rw [hP]
    exact (weightedSteps_lower hp₀ (fun i hi => sub_nonneg.mpr ((hvc i hi).trans (hcd i hi)))
      (fun i hi => sub_le_self _ (hv i hi)) hp).1
  refine ⟨hpos, ?_⟩
  have h₀ : evalAt c = commonCoeff m n x w 0 := by
    simpa only [eval_commonLine, zero_mul, mul_zero, add_zero] using
      commonLine_zero hnm hx hS w f
  have h₁ : evalAt d = (commonLine m n x w S f).eval 1 := by
    rw [eval_commonLine]; simp only [one_mul]; rfl
  have h₂ : evalAt (fun i => c i - v i) = (commonLine m n x w S g).eval (-1) := by
    rw [eval_commonLine]; simp only [neg_one_mul, mul_neg, ← sub_eq_add_neg]; rfl
  have hneg := commonLine_pos_nonpos hnm hx hS hw hb hg (t := -1) (by norm_num)
  have hleft := common_negative hn hnm hx hS hw hb ha ha' hd hg
  obtain ⟨hposf, hright, _⟩ := common_positive hn hnm hx hS hw hb ha ha' hd hf
    hL hL' hh hh' hdim hs hs₂
  change evalAt (fun i => c i - v i) / evalAt c ≤ evalAt (fun i => d i - v i) / evalAt d at hr
  have heval : evalAt (fun i => d i - v i) = P.eval x :=
    congrArg (fun q : Polynomial ℝ => q.eval x) hP.symm
  rw [h₂, h₀, h₁, heval] at hr
  have hc := commonCoeff_pos hnm hx hw hb (show 0 < n by omega)
  have hlog := log_le_log (div_pos hneg hc) hr
  rw [log_div hneg.ne' hc.ne', log_div hpos.pos.ne' hposf.ne'] at hlog
  dsimp only at hleft
  rw [log_div hneg.ne' hc.ne'] at hleft
  rw [log_div hposf.ne' hc.ne'] at hright
  rw [log_div hpos.pos.ne' hc.ne']
  unfold a
  linarith only [hleft, hright, hlog]

omit hx hb ha ha' hd hdim in
/-- The common polynomial comparison. The factor x^(m−n)
appears because the polynomial is represented before division by that
power of x. -/
theorem common_bound (hw' : w ≤ 1) (hh₃ : h^3 = ((√m + √n)/(√m * √n))^2)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1.6) (he : x = (√m + √n)^2 + √m * √n * h^2 * ξ)
    (hscale : 0.60*h ≤ 1 - sharpRatio m n x)
    {g : ι → ℝ} (hg : ∀ i ∈ S, 0 ≤ g i) (hg' : ∀ i ∈ S, g i ≤ 1/2) :
    let a := alphaStar (commonRatio m n x) w
    let P := weightedSteps S (fun i => 1 + √((n:ℝ)/m) * (f i - g i)) (commonSeed m n w)
    Above P x ∧
      -a * ((∑ i ∈ S, f i) - ∑ i ∈ S, g i) - (∑ i ∈ S, g i^2)/2 -
        h^2 * (4.42*L + 0.84*(∑ i ∈ S, g i)^2) ≤
        log (P.eval x / (x^(m-n) * (evolve m (X^n)).eval x * (1-w*sharpRatio m n x))) := by
  have hn₁ : 1 ≤ n := by omega
  have hx' : (√m + √n)^2 ≤ x := by rw [he]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨hB, ha₀, ha₁, _, ha₂⟩ :=
    common_coefficients hn₁ hnm hh hh' hh₃ hξ hξ' he hscale hw hw'
  have ha' := (show (0:ℝ) ≤ 0.91 by norm_num).trans ha₀
  have hres := common_signed hn hnm hx' hS hw hB ha' ha₁ ha₂ hf hL hL' hh hh'
    (common_scale hn₁ hnm hh₃).2.1 hs hs₂ hg hg'
  simpa only [commonCoeff_zero, commonRatio_zero hn₁ hnm] using hres

end CommonBound

end SubGaussian.UpperTails
