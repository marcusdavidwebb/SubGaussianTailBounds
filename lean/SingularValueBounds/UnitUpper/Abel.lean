import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SingularValueBounds.UnitUpper.Displacement
import SingularValueBounds.UnitUpper.Projection
import SingularValueBounds.UnitUpper.SphericalBound
import SingularValueBounds.UnitUpper.Stopping

/-! # The two intervals in the Abel comparison -/

namespace SubGaussian.UpperTails

section AbelLong

open Real

private lemma exp_left : exp (-0.93 * (11/4)) ≤ 0.08 := by
  rw [show (-0.93 : ℝ) * (11/4) = -(2 * 1 + 0.5575) by norm_num,
    exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), exp_add,
    show (2 : ℝ) = ↑(2 : ℕ) by norm_num, exp_nat_mul]
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 2)
    (quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.5575 by norm_num))
    (by norm_num) (by positivity)
  linarith only [h]

private lemma exp_right : exp (-0.93 * (19/4)) ≤ 0.01225 := by
  rw [show (-0.93 : ℝ) * (19/4) = -(4 * 1 + 0.4175) by norm_num,
    exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), exp_add,
    show (4 : ℝ) = ↑(4 : ℕ) by norm_num, exp_nat_mul]
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4)
    (quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.4175 by norm_num))
    (by norm_num) (by positivity)
  linarith only [h]

/-- On the bounded interval use the chord of the exponential and the tangent
to the square root at 0.96². -/
private lemma abel_interval {J V : ℝ} (hJ : 11/4 ≤ J) (hJ' : J ≤ 19/4)
    (hv : V ≤ 0.194 * J) : √V + 3 * exp (-0.93 * J) < 1 := by
  let a := (19/4 - J)/2
  let b := (J - 11/4)/2
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hchord : exp (-0.93 * J) ≤ a * 0.08 + b * 0.01225 := calc
    _ = exp (a * (-0.93 * (11/4)) + b * (-0.93 * (19/4))) := by unfold a b; ring_nf
    _ ≤ a * exp (-0.93 * (11/4)) + b * exp (-0.93 * (19/4)) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb (by unfold a b; ring)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left exp_left ha)
      (mul_le_mul_of_nonneg_left exp_right hb)
  have ht : 1.92 * √(0.194 * J) ≤ 0.194 * J + 0.96^2 := by
    linarith only [sq_nonneg (√(0.194 * J) - 0.96),
      sq_sqrt (show 0 ≤ 0.194 * J by linarith)]
  unfold a b at hchord
  linarith only [hJ, hchord, ht, sqrt_le_sqrt hv]

/-- The tangent to log at 0.12 gives a uniform upper bound on R(b).
Choose c so that c/2 − 9/4 = 0.12 (1.13 c + 9/8), cancelling the linear term. -/
private lemma abel_envelope {b : ℝ} (hb : 0 < b) :
    0.465 * √b * exp (-1.13*b) * (9/4 * log (16/(3*b)) - 1.83 - 9/8*b) ≤ 0.926 := by
  let c : ℝ := 2.385 / 0.3644
  have ht := log_le_sub_one_of_pos (show 0 < b / ((3 : ℝ) / 5^2) by positivity)
  rw [log_div hb.ne' (by norm_num), log_div (by norm_num) (by norm_num), log_pow] at ht
  have hq : 9/4 * log (16/(3*b)) - 1.83 - 9/8*b ≤
      c * exp (-1.191 - log b/2 + 1.13*b) := by
    rw [log_div (by norm_num) (by positivity), log_mul (by norm_num) hb.ne',
      show (16 : ℝ) = 2^4 by norm_num, log_pow]
    unfold c
    push_cast at ht ⊢
    linarith only [ht, log_two_lt_d9, log_three_gt_d9, log_five_gt_d9,
      add_one_le_exp (-1.191 - log b/2 + 1.13*b)]
  calc
    _ ≤ 0.465 * √b * exp (-1.13*b) * (c * exp (-1.191 - log b/2 + 1.13*b)) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 0.465 * c * (√b * exp (-1.13*b) * exp (-1.191 - log b/2 + 1.13*b)) := by ring
    _ = 0.465 * c * exp (-1.191) := by
      rw [← exp_log (sqrt_pos.mpr hb), log_sqrt hb.le, ← exp_add, ← exp_add]
      ring_nf
    _ ≤ _ := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
        show (1.191 : ℝ) = 1 + 0.191 by norm_num, exp_add]
      have h := mul_le_mul exp_one_gt_d9.le
        (quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.191 by norm_num))
        (by norm_num) (exp_pos _).le
      unfold c
      linarith only [h]

/-- Contradiction from the two scalar bounds on V = q(Vᵣ + 1) for J ≥ 11/4. -/
theorem abel_long {J b V : ℝ} (hJ : 11/4 ≤ J) (hb : 0 < b)
    (hv : V ≤ 0.194 * J)
    (hr : 19/4 ≤ J → V ≤ 0.465 * √b * exp (-1.13*b) *
      (9/4 * log (16/(3*b)) - 1.83 - 9/8*b))
    (hl : 1 ≤ √V + 3 * exp (-0.93 * J)) : False := by
  rcases le_total J (19/4) with hj | hj
  · exact (abel_interval hJ hj hv).not_ge hl
  · have hs : √V ≤ 0.963 := by
      apply sqrt_le_iff.mpr
      exact ⟨by norm_num, ((hr hj).trans (abel_envelope hb)).trans (by norm_num)⟩
    have he := (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hj (show (-0.93 : ℝ) ≤ 0 by norm_num))).trans exp_right
    linarith only [hs, he, hl]

end AbelLong

section AbelLongRate

open Real

variable {J s r b C : ℝ}

/-- Compare the test at (J,s²) with its value at (u,v), using tangents
to log at u and at s². -/
private lemma small_sq {u v : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hu : 9 / 4 ≤ u) (hJ : u ≤ J) (hv : 0 < v)
    (he : 9/4 * log (u/v) - 2 ≤ u - 5*v/8)
    (ht : J - 5*s^2/8 < 9/4*log (J/s^2) - 2) :
    s^2 < v := by
  by_contra! h
  have hu₀ : 0 < u := by linarith
  have hJ₀ := hu₀.trans_le hJ
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hJ₀ hu₀)) hu₀.le
  rw [mul_sub, mul_div_cancel₀ _ hu₀.ne', mul_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hu (log_nonneg ((one_le_div hu₀).mpr hJ))
  have h₃ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hv (sq_pos_of_pos hs))) (sq_nonneg s)
  rw [mul_sub, mul_div_cancel₀ _ (sq_pos_of_pos hs).ne', mul_one] at h₃
  have h₄ := mul_le_mul_of_nonpos_right (pow_le_one₀ hs.le hs' (n := 2))
    (log_nonpos (div_nonneg hv.le (sq_nonneg s)) ((div_le_one (sq_pos_of_pos hs)).mpr h))
  simp only [log_div hJ₀.ne' hu₀.ne', log_div hv.ne' (sq_pos_of_pos hs).ne',
    log_div hJ₀.ne' (sq_pos_of_pos hs).ne', log_div hu₀.ne' hv.ne'] at h₁ h₂ h₃ h₄ he ht
  linarith only [h₁, h₂, h₃, h₄, he, ht, h]

private lemma exp_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x^2/2 + x^3/6 ≤ exp x := by
  refine le_trans ?_ (sum_le_exp_of_nonneg hx 4)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma exp_two : 7.38 ≤ exp 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  linarith only [mul_le_mul exp_one_gt_d9.le exp_one_gt_d9.le (by norm_num) (exp_pos _).le]

private lemma sq_bounds (hs : 0 < s) (hs' : s ≤ 1) (hJ : 11/4 ≤ J)
    (ht : J - 5*s^2/8 < 9/4*log (J/s^2) - 2) :
    s^2 < 0.38 ∧ (19/4 ≤ J → s^2 < 0.27) := by
  constructor
  · apply small_sq hs hs' (by norm_num) hJ (by norm_num) _ ht
    have h : log (11/4 / 0.38) ≤ 2 :=
      (log_le_iff_le_exp (by norm_num)).mpr (by linarith only [exp_two])
    linarith only [h]
  · intro hj
    apply small_sq hs hs' (by norm_num) hj (by norm_num) _ ht
    have h : log (19/4 / 0.27) ≤ 2.9 := by
      rw [log_le_iff_le_exp (by norm_num), show (2.9:ℝ) = 2 + 0.9 by norm_num, exp_add]
      linarith only [mul_le_mul exp_two (exp_cubic (show (0:ℝ) ≤ 0.9 by norm_num))
        (by norm_num) (exp_pos _).le]
    linarith only [h]

private lemma q_bound (hs : s^2 < 0.38) :
    1 - exp (-(s^2)/2) ≤ s^2/2 * exp (-(s^2)/5) := by
  have habs : |-(s^2)/2| = s^2/2 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num)]
  have h := (abs_le.mp (exp_bound (show |-(s^2)/2| ≤ 1 by rw [habs]; linarith)
    (show 0 < 3 by decide))).1
  rw [habs] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h, mul_le_mul_of_nonneg_left (add_one_le_exp (-(s^2)/5)) (sq_nonneg s),
    mul_le_mul_of_nonneg_right hs.le (sq_nonneg (s^2)), sq_nonneg (s^2)]

lemma exp_one_point_six : exp 1.6 ≤ 4.96 := by
  apply le_of_mul_le_mul_left _ (exp_pos 0.4)
  rw [← exp_add, show (0.4 : ℝ) + 1.6 = 1 + 1 by norm_num, exp_add]
  linarith only [mul_le_mul exp_one_lt_d9.le exp_one_lt_d9.le (exp_pos _).le (by norm_num),
    exp_cubic (show (0:ℝ) ≤ 0.4 by norm_num)]

private lemma ratio_threshold (hr : 0.61 < r)
    (hb : (1-r^2)^2 < 1 - exp (-(s^2)/2)) (hs : s^2 < 0.38) : 0.748 < r := by
  by_contra! h
  have h₁ : 1 - (0.748 : ℝ)^2 ≤ 1 - r^2 := by nlinarith
  linarith only [pow_le_pow_left₀ (by norm_num : 0 ≤ 1 - (0.748:ℝ)^2) h₁ 2,
    add_one_le_exp (-(s^2)/2), hb, hs]

/-- The tangent and the chord of log on the range of r. -/
private lemma log_factor (hl : 0.748 < r) (hu : r < 1) :
    let C := 2 / ((1+r)*√r)
    (1-r^2) / 2 ≤ log C ∧ log C ≤ 0.64 * (1-r^2) := by
  intro C
  have hr : 0 < r := by linarith
  have hC : log C = -log ((1+r)/2) - log r / 2 := by
    unfold C
    rw [log_div (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
      log_sqrt hr.le, log_div (by positivity) (by norm_num)]
    ring
  rw [hC]
  constructor
  · linarith only [log_le_sub_one_of_pos hr,
      log_le_sub_one_of_pos (show 0 < (1+r)/2 by positivity), sq_nonneg (1-r)]
  let t := (1-r)*250/63
  have ht : 0 ≤ t := by
    unfold t
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (by norm_num)) (by norm_num)
  have ht' : 0 ≤ 1 - t := by unfold t; linarith
  have chord {x a : ℝ} (hx : 0 < x) (h : 1 ≤ x * exp a) :
      t * (-a) ≤ log (t*x + (1-t)) := by
    have he : -a ≤ log x := by
      rw [le_log_iff_exp_le hx, exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
      exact h
    have hf := strictConcaveOn_log_Ioi.concaveOn.2 hx (show (0 : ℝ) < 1 by norm_num)
      ht ht' (by ring)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, log_one, mul_zero, add_zero] at hf
    exact (mul_le_mul_of_nonneg_left he ht).trans hf
  have h₁ := chord (x := 0.748) (a := 0.291) (by norm_num)
    (by linarith only [exp_cubic (show (0:ℝ) ≤ 0.291 by norm_num)])
  have h₂ := chord (x := 0.874) (a := 0.135) (by norm_num)
    (by linarith only [exp_cubic (show (0:ℝ) ≤ 0.135 by norm_num)])
  rw [show t * 0.748 + (1-t) = r by unfold t; ring] at h₁
  rw [show t * 0.874 + (1-t) = (1+r)/2 by unfold t; ring] at h₂
  unfold t at h₁ h₂
  linarith only [h₁, h₂, mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hu.le), hu]

/-- The common bound from which the short and long estimates follow. -/
private lemma variance_bound (hJ : 0 < J) (hb : 0 < b) (hC : 0 < C)
    (hl : b/2 ≤ log C) (hu : log C ≤ 0.64*b)
    (hs : s^2 < 0.38) (he : s^2 / 2 = 3/32 * J * b * C) :
    (1 - exp (-(s^2)/2)) * exp (1.6 * (1-b)) / √b ≤
      0.465 * J * √b * exp (-(0.96 + 0.0375*J)*b) := by
  have hc : 1 ≤ C := (one_le_exp (by linarith : 0 ≤ log C)).trans_eq (exp_log hC)
  have hsq := le_mul_of_one_le_right (show 0 ≤ 3/32 * J * b by positivity) hc
  have hex : log C + (-(s^2)/5 + 1.6*(1-b)) ≤ 1.6 + (-(0.96 + 0.0375*J)*b) := by
    linarith only [hu, he, hsq]
  calc
    _ ≤ (s^2/2 * exp (-(s^2)/5)) * exp (1.6 * (1-b)) / √b := by gcongr; exact q_bound hs
    _ = 3/32 * J * √b * exp (log C + (-(s^2)/5 + 1.6*(1-b))) := by
      rw [he, exp_add, exp_log hC, exp_add]
      field_simp
      rw [sq_sqrt hb.le]
    _ ≤ 3/32 * J * √b * exp (1.6 + (-(0.96 + 0.0375*J)*b)) := by gcongr
    _ ≤ _ := by
      rw [exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [mul_le_mul_of_nonneg_left exp_one_point_six (show 0 ≤ J * √b by positivity)])
          (exp_pos _).le

private lemma envelope (hb : 0 < b) :
    0.465 * √b * exp (-1.06 * b) ≤ 0.194 := by
  rw [show -1.06 * b = -(1.06*b) by ring, exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt hb.le, sq (exp _), ← exp_add]
  have h₀ : 2.12*b ≤ exp (1.06*b + 1.06*b - 1) := by
    linarith only [add_one_le_exp (1.06*b + 1.06*b - 1)]
  have h₁ := mul_le_mul h₀ exp_one_gt_d9.le (by norm_num) (exp_pos _).le
  rw [← exp_add, sub_add_cancel] at h₁
  linarith only [h₁, hb]

private lemma long_log (hJ : 0 < J) (hb : 0 < b) (hC : 0 < C)
    (hl : b/2 ≤ log C) (hs : s^2 < 0.27)
    (he : s^2 / 2 = 3/32 * J * b * C)
    (ht : J - 5*s^2/8 < 9/4*log (J/s^2) - 2) :
    J ≤ 9/4 * log (16/(3*b)) - 1.83 - 9/8*b := by
  have h : J / s^2 = 16 / (3*b) / C := by
    rw [show s^2 = 3/16 * J * b * C by linarith only [he]]
    field_simp
  rw [h, log_div (by positivity) hC.ne'] at ht
  linarith only [ht, hl, hs]

/-- The displacement test and survival bound contradict (abel:long). -/
theorem abel_long_rate (hs : 0 < s) (hs' : s ≤ 1) (hr : 0.61 < r) (hr' : r < 1)
    (hb : (1-r^2)^2 < 1 - exp (-(s^2)/2)) (hJ : 11/4 ≤ displacement s r)
    (hrate : let J := displacement s r
             J - 5*s^2/8 < 9/4*log (J/s^2) - 2) :
    let J := displacement s r
    let V := (1 - exp (-(s^2)/2)) * exp (1.6*r^2) / √(1-r^2)
    ¬ (1 ≤ √V + 3*exp (-0.93*J)) := by
  intro J V
  let b := 1 - r^2
  let C := 2 / ((1+r)*√r)
  have hr₀ : 0 < r := by linarith
  have hb₀ : 0 < b := sub_pos.mpr (pow_lt_one₀ hr₀.le hr' (by decide))
  have hC : 0 < C := by unfold C; positivity
  have hJ₀ : 0 < J := lt_of_lt_of_le (by norm_num) hJ
  obtain ⟨hs₂, hs₃⟩ := sq_bounds hs hs' hJ hrate
  obtain ⟨hl, hu⟩ := log_factor (ratio_threshold hr hb hs₂) hr'
  have he : s^2 / 2 = 3/32 * J * b * C := by
    have := sub_pos.mpr hr'
    unfold J displacement b C
    field_simp
    ring
  have hv : V ≤ 0.465 * J * √b * exp (-(0.96 + 0.0375*J)*b) := by
    have h := variance_bound hJ₀ hb₀ hC hl hu hs₂ he
    rwa [show 1-b = r^2 by unfold b; ring] at h
  apply abel_long hJ hb₀
  · have ha : -(0.96 + 0.0375*J)*b ≤ -1.06*b :=
      mul_le_mul_of_nonneg_right (by linarith only [hJ]) hb₀.le
    calc
      V ≤ 0.465 * J * √b * exp (-1.06*b) := hv.trans (by gcongr)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (envelope hb₀) hJ₀.le]
  · intro hj
    have ha : -(0.96 + 0.0375*J)*b ≤ -1.13*b :=
      mul_le_mul_of_nonneg_right (by linarith only [hj]) hb₀.le
    have hlog := long_log hJ₀ hb₀ hC hl (hs₃ hj) he hrate
    calc
      V ≤ 0.465 * J * √b * exp (-1.13*b) := hv.trans (by gcongr)
      _ = 0.465 * √b * exp (-1.13*b) * J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

end AbelLongRate

section AbelShortRate

open Real

variable {r s J b D : ℝ}

private lemma ratio_interval (hr : 0.61 < r) (hr' : r < 1)
    (hb : (1-r^2)^2 < 1 - exp (-(s^2)/2)) (hJ : displacement s r ≤ 11/4) :
    0.82 < r ∧ 1 - r^2 < 0.32 := by
  have hr₀ : 0 < r := by linarith
  have h₁ := sub_pos.mpr hr'
  have hq : (1-r^2)^2 < s^2/2 :=
    hb.trans_le (by linarith only [add_one_le_exp (-(s^2)/2)])
  unfold displacement at hJ
  rw [div_le_iff₀ (by positivity)] at hJ
  have h : (1 - r^2) * ((1+r)*√r) < 33/64 := by
    apply lt_of_mul_lt_mul_left _ h₁.le
    linarith only [hJ, mul_lt_mul_of_pos_right hq (sqrt_pos.mpr hr₀)]
  have hb₀ := sub_pos.mpr (pow_lt_one₀ hr₀.le hr' (by decide : 2 ≠ 0))
  have step (x y : ℝ) (hx : x ≤ r) (hy : y ^ 2 ≤ x) (hy₀ : 0 ≤ y) (hx₀ : 0 ≤ 1+x) :
      (1-r^2) * ((1+x)*y) < 33/64 := by
    have hyt := (le_sqrt hy₀ hr₀.le).mpr (hy.trans hx)
    exact lt_of_le_of_lt (by gcongr) h
  have h₀ : 1-r^2 < 0.42 := by
    linarith only [step _ 0.78 hr.le (by norm_num) (by norm_num) (by norm_num)]
  have h₂ : 0.76 ≤ r := by nlinarith
  have h₃ : 1-r^2 < 0.34 := by
    linarith only [step _ 0.87 h₂ (by norm_num) (by norm_num) (by norm_num)]
  have h₄ : 0.81 ≤ r := by nlinarith
  have h₅ : 1-r^2 < 0.32 := by
    linarith only [step _ 0.9 h₄ (by norm_num) (by norm_num) (by norm_num)]
  exact ⟨by nlinarith, h₅⟩

/-- Multiply through by the denominator and factor out 1 − √r. -/
private lemma short_factor (hr : 0.82 < r) (hr' : r < 1) :
    2 / ((1+r)*√r) ≤ 1 + 0.7*(1-r^2) := by
  have hr₀ : 0 < r := by linarith
  let t := √r
  have ht : 0.9 ≤ t := (le_sqrt (by norm_num) hr₀.le).mpr (by linarith)
  have ht' : t ≤ 1 := (sqrt_le_left (by norm_num)).mpr (by linarith)
  have hpoly : 0 ≤ -2 - 0.3*t - 0.3*t^2 + 1.4*t^3 + 1.4*t^4 + 0.7*t^5 + 0.7*t^6 := by
    linarith only [ht', pow_le_one₀ (by unfold t; positivity) ht' (n := 2),
      pow_le_pow_left₀ (by norm_num) ht 3, pow_le_pow_left₀ (by norm_num) ht 4,
      pow_le_pow_left₀ (by norm_num) ht 5, pow_le_pow_left₀ (by norm_num) ht 6]
  rw [div_le_iff₀ (by positivity)]
  change 2 ≤ (1 + 0.7 * (1 - r ^ 2)) * ((1 + r) * t)
  have he : t ^ 2 = r := sq_sqrt hr₀.le
  rw [← he]
  linarith only [mul_nonneg (sub_nonneg.mpr ht') hpoly]

/-- The complementary probability q and the remaining margin D for
the short interval of displacements. -/
theorem abel_short_range (hs : 0 < s) (hr : 0.61 < r) (hr' : r < 1)
    (hb : (1-r^2)^2 < 1 - exp (-(s^2)/2)) (hJ : displacement s r ≤ 11/4) :
    let J := displacement s r
    let b := 1 - r^2
    let q := 1 - exp (-(s^2)/2)
    let D := q - b^2
    0.82 < r ∧ b < 0.32 ∧ q ≤ (0.116 * J)^2 ∧
      D ≤ b * (3*J/32 - 0.81*b) ∧ D ≤ (0.06 * J)^2 := by
  intro J b q D
  obtain ⟨hr₁, hb₁⟩ := ratio_interval hr hr' hb hJ
  have hr₀ : 0 < r := by linarith
  have hb₀ : 0 < b := sub_pos.mpr (pow_lt_one₀ hr₀.le hr' (by decide))
  have hJ₀ : 0 < J := by have := sub_pos.mpr hr'; unfold J displacement; positivity
  have hq : q ≤ 3 * J / 32 * b * (1 + 0.7 * b) := by
    have he : s^2/2 = 3 * J / 32 * b * (2 / ((1+r)*√r)) := by
      have := sub_pos.mpr hr'
      unfold J displacement b
      field_simp
      ring
    refine le_trans (show q ≤ s^2/2 by unfold q; linarith only [add_one_le_exp (-(s^2)/2)]) ?_
    rw [he]
    exact mul_le_mul_of_nonneg_left (short_factor hr₁ hr') (by positivity)
  change b < 0.32 at hb₁
  change J ≤ 11/4 at hJ
  change b^2 < q at hb
  have hbq : q ≤ 0.116 * J * b := by
    linarith only [hq, mul_le_mul_of_nonneg_left hb₁.le (mul_pos hJ₀ hb₀).le,
      mul_pos hJ₀ hb₀]
  have hj : b ≤ 0.116 * J := by
    apply le_of_mul_le_mul_right _ hb₀
    linarith only [hb, hbq]
  have hd : D ≤ b * (3*J/32 - 0.81*b) := by
    unfold D
    linarith only [hq, mul_le_mul_of_nonneg_right hJ (sq_nonneg b), sq_nonneg b]
  refine ⟨hr₁, hb₁, ?_, hd, ?_⟩
  · rw [sq]
    exact hbq.trans (mul_le_mul_of_nonneg_left hj (by positivity))
  · linarith only [hd, sq_nonneg (0.9*b - (5/96)*J), sq_nonneg J]

/-- A tangent to the cubic at t = 0.1965 bounds t(3/32 − 0.81 t²). -/
private lemma cubic_bound {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    y * (3 * z^2 / 32 - 0.81*y^2) ≤ (2 * 0.81 * 0.1965^3) * z^3 := by
  linarith only [mul_nonneg (sq_nonneg (y - 0.1965*z))
    (show 0 ≤ y + 2*0.1965*z by positivity), mul_nonneg hy (sq_nonneg z)]

private lemma variance_loss {V A c : ℝ} (hJ : 4/3 ≤ J) (hJ' : J ≤ 11/4)
    (hb : 0 < b) (hD : 0 ≤ D) (hd : D ≤ b*(3*J/32 - 0.81*b))
    (hd' : D ≤ (0.06*J)^2) (hv : V ≤ A / √b) (hA : 0 < A)
    (hc : 0.247 ≤ c) (hc' : c ≤ 0.294)
    (hac : A * (2 * 0.81 * 0.1965^3) ≤ c^2) :
    D + √(D * (V - 1)) ≤ c * J ^ (3/4 : ℝ) + 0.001 * J ^ 2 := by
  let M := c * J ^ (3/4 : ℝ)
  have hj : 1 ≤ J := by linarith
  have hj₀ : 0 < J := by linarith
  have hm : 0.247 ≤ M := hc.trans
    (le_mul_of_one_le_right (by linarith) (one_le_rpow hj (by norm_num)))
  have hm' : M ≤ 0.65 := by
    have hpow : J ^ (3/4 : ℝ) ≤ 2.2 := by
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
      rw [← rpow_mul_natCast hj₀.le, show (3/4 : ℝ) * (↑(4:ℕ)) = (↑(3:ℕ)) by norm_num,
        rpow_natCast]
      linarith only [pow_le_pow_left₀ hj₀.le hJ' 3]
    exact (mul_le_mul hc' hpow (by positivity) (by norm_num)).trans (by norm_num)
  have hprod : D * V ≤ M^2 := by
    calc
      _ ≤ b * (3 * J / 32 - 0.81 * b) * (A / √b) :=
        (mul_le_mul_of_nonneg_left hv hD).trans (mul_le_mul_of_nonneg_right hd (by positivity))
      _ = A * (√b * (3 * J / 32 - 0.81 * b)) := by
        field_simp
        rw [sq_sqrt hb.le, mul_comm]
      _ ≤ A * ((2 * 0.81 * 0.1965^3) * (√J)^3) := by
        have h := cubic_bound (sqrt_nonneg b) (sqrt_nonneg J)
        rw [sq_sqrt hj₀.le, sq_sqrt hb.le] at h
        exact mul_le_mul_of_nonneg_left h hA.le
      _ ≤ c^2 * (√J)^3 := by rw [← mul_assoc]; gcongr
      _ = M^2 := by
        unfold M
        rw [mul_pow, sqrt_eq_rpow, ← rpow_mul_natCast hj₀.le, ← rpow_mul_natCast hj₀.le]
        norm_num
  have hd₀ : D ≤ 0.03 := by
    linarith only [hd', pow_le_pow_left₀ hj₀.le hJ' 2]
  have hsqrt : √(D * (V - 1)) ≤ M - 0.75 * D := by
    rw [sqrt_le_left (by linarith)]
    linarith only [hprod, mul_le_mul_of_nonneg_right hm' hD, hD, sq_nonneg D]
  change _ ≤ M + _
  linarith only [hsqrt, hd', sq_nonneg J]

private lemma variance_envelope {g : ℝ} (hr : 0 < r) (hr' : r < 1) (hg : g^2 ≤ r) :
    exp (1.6 * g^2) / √(1-g^2) ≤ 7.02 / √(1-r^2) ∧
    (g^2 ≤ r^2 → exp (1.6 * g^2) / √(1-g^2) ≤ 4.96 / √(1-r^2)) := by
  have hg₁ := sub_pos.mpr (hg.trans_lt hr')
  have hr₁ := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide : 2 ≠ 0))
  have h : exp (1.6 * g^2) ≤ 4.96 :=
    (exp_le_exp.mpr (mul_le_of_le_one_right (by norm_num) (hg.trans hr'.le))).trans exp_one_point_six
  constructor
  · refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt hr₁.le, sq_sqrt hg₁.le]
    linarith only [hg, sq_nonneg (1-r), hr']
  · intro hgg
    gcongr

/-- Bound the variance loss separately on the two portions of the short
Abel interval. Only the lower bound on u is needed for the estimate. -/
theorem abel_short_loss {u : ℝ} (hs : 0 < s) (hr : 0.61 < r) (hr' : r < 1)
    (hb : (1-r^2)^2 < 1 - exp (-(s^2)/2))
    (hJ : 4/3 ≤ displacement s r) (hJ' : displacement s r ≤ 11/4) (hu : 1/2 ≤ u) :
    let J := displacement s r
    let D := 1 - exp (-(s^2)/2) - (1-r^2)^2
    let g := r ^ u
    D + √(D * (exp (1.6 * g^2) / √(1-g^2) - 1)) ≤
      (if 1 ≤ u then 0.247 else 0.294) * J ^ (3/4 : ℝ) + 0.001 * J ^ 2 := by
  intro J D g
  have hr₀ : 0 < r := by linarith
  have hb₀ := sub_pos.mpr (pow_lt_one₀ hr₀.le hr' (by decide : 2 ≠ 0))
  obtain ⟨_, _, _, hd, hd'⟩ := abel_short_range hs hr hr' hb hJ'
  have hg : g^2 ≤ r := by
    unfold g
    rw [← rpow_mul_natCast hr₀.le]
    exact (rpow_le_rpow_of_exponent_ge hr₀ hr'.le (show (1:ℝ) ≤ u * ↑(2:ℕ) by
      push_cast; linarith)).trans_eq (rpow_one r)
  obtain ⟨hv, hv'⟩ := variance_envelope hr₀ hr' hg
  split
  · rename_i hu'
    have hgg : g ^ 2 ≤ r ^ 2 := by
      have h : g ≤ r :=
        (rpow_le_rpow_of_exponent_ge hr₀ hr'.le hu').trans_eq (rpow_one r)
      exact pow_le_pow_left₀ (by unfold g; positivity) h 2
    exact variance_loss hJ hJ' hb₀ (sub_nonneg.mpr hb.le) hd hd'
      (hv' hgg) (by norm_num) le_rfl (by norm_num) (by norm_num)
  · exact variance_loss hJ hJ' hb₀ (sub_nonneg.mpr hb.le) hd hd'
      hv (by norm_num) (by norm_num) le_rfl (by norm_num)

end AbelShortRate

section AbelIntegrals

open Real MeasureTheory Set

variable {η L : ℝ}

private lemma primitive_integral {F f : ℝ → ℝ} (hL : η ≤ L) (hc : ContinuousOn F (Icc η L))
    (hd : ∀ x ∈ Ioo η L, HasDerivAt F (f x) x) (hs : ∀ x ∈ Ioo η L, 0 ≤ f x) :
    IntegrableOn f (Ioo η L) ∧ (∫ x in Ioo η L, f x) = F L - F η := by
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hs
  refine ⟨by rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at hi, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr hi)

/-- The singularity at the left endpoint is integrable. -/
theorem abel_mass (hη : 0 ≤ η) (hL : η ≤ L) :
    IntegrableOn (abelDensity η) (Ioo η L) ∧
      (∫ u in Ioo η L, abelDensity η u) = 2 / π * arctan (√((L-η)/(1+η))) := by
  let F := fun u : ℝ => 2 / π * arctan (√(u-η) / √(1+η))
  have hc : ContinuousOn F (Icc η L) := by unfold F; fun_prop (disch := positivity)
  have hd (u : ℝ) (hu : u ∈ Ioo η L) : HasDerivAt F (abelDensity η u) u := by
    have h₀ := sub_pos.mpr hu.1
    have hu₀ := hη.trans_lt hu.1
    have h := ((hasDerivAt_id' u).sub_const η).sqrt h₀.ne'
    convert! (h.div_const (√(1+η))).arctan.const_mul (2 / π) using 1
    unfold abelDensity
    rw [div_pow, sq_sqrt h₀.le, sq_sqrt (by positivity)]
    field_simp
    rw [sq_sqrt (by positivity)]
    ring
  have hs (u : ℝ) (hu : u ∈ Ioo η L) : 0 ≤ abelDensity η u := by
    have := hη.trans_lt hu.1
    unfold abelDensity
    positivity
  have h := primitive_integral hL hc hd hs
  simpa [F, sqrt_div (sub_nonneg.mpr hL)] using h

private noncomputable def qPrimitive (η u : ℝ) :=
  let y := √(u-η)
  √(1+η) / (2*π) *
    ((1+η)*(2-η)*y + (1-2*η)/3 * y^3 - y^5 / 5)

private lemma qPrimitive_deriv {u : ℝ} (hη : 0 ≤ η) (hu : η < u) :
    HasDerivAt (qPrimitive η) (abelDensity η u * abelQ u) u := by
  have h₀ := sub_pos.mpr hu
  have hu₀ := hη.trans_lt hu
  have h := ((hasDerivAt_id' u).sub_const η).sqrt h₀.ne'
  have hd := ((h.const_mul ((1+η)*(2-η))).add ((h.pow 3).const_mul ((1-2*η)/3))).sub
    ((h.pow 5).div_const 5)
  convert! hd.const_mul (√(1+η)/(2*π)) using 1
  unfold abelDensity abelQ
  norm_num
  rw [pow_mul (√(u-η)) 2 2, sq_sqrt h₀.le]
  field_simp
  ring

private theorem abel_moment (hη : 0 ≤ η) (hL : η ≤ L) (h₂ : L ≤ 2) :
    IntegrableOn (fun u => abelDensity η u * abelQ u) (Ioo η L) ∧
      (∫ u in Ioo η L, abelDensity η u * abelQ u) = qPrimitive η L := by
  have hc : ContinuousOn (qPrimitive η) (Icc η L) := by unfold qPrimitive; fun_prop
  have hs (u : ℝ) (hu : u ∈ Ioo η L) : 0 ≤ abelDensity η u * abelQ u := by
    have := hη.trans_lt hu.1
    have := sub_nonneg.mpr (hu.2.le.trans h₂)
    unfold abelDensity abelQ
    positivity
  have h := primitive_integral hL hc (fun _ hu => qPrimitive_deriv hη hu.1) hs
  have h₀ : qPrimitive η η = 0 := by simp [qPrimitive]
  rwa [h₀, sub_zero] at h

private lemma mass_third (hη : 0 ≤ η) (hL : η ≤ L)
    (he : (L-η)/(1+η) = 1/3) :
    (∫ u in Ioo η L, abelDensity η u) = 1/3 := by
  rw [(abel_mass hη hL).2, he, sqrt_div (by norm_num), sqrt_one, one_div,
    arctan_inv_sqrt_three]
  field_simp
  norm_num

theorem short_mass :
    (∫ u in Ioo (1/2) 2, abelDensity (1/2) u) = 1/2 := by
  rw [(abel_mass (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 2)).2,
    show (2-(1:ℝ)/2)/(1+1/2) = 1 by norm_num, sqrt_one, arctan_one]
  field_simp
  norm_num

theorem short_left_mass :
    (∫ u in Ioo (1/2) 1, abelDensity (1/2) u) = 1/3 :=
  mass_third (by norm_num) (by norm_num) (by norm_num)

theorem long_mass :
    (∫ u in Ioo 1 (5/3), abelDensity 1 u) = 1/3 :=
  mass_third (by norm_num) (by norm_num) (by norm_num)

theorem short_moment :
    IntegrableOn (fun u => abelDensity (1/2) u * abelQ u) (Ioo (1/2) 2) ∧
    0.859 / 2 ≤ ∫ u in Ioo (1/2) 2, abelDensity (1/2) u * abelQ u := by
  obtain ⟨hi, he⟩ := abel_moment (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 2) le_rfl
  refine ⟨hi, ?_⟩
  rw [he]
  have h : qPrimitive (1/2) 2 = 27 / (20 * π) := by
    unfold qPrimitive
    dsimp only
    rw [show 2-(1:ℝ)/2 = 1+1/2 by norm_num]
    generalize hz : √(1+(1:ℝ)/2) = z
    have hsq : z ^ 2 = 1+1/2 := hz ▸ sq_sqrt (by norm_num : (0:ℝ) ≤ 1+1/2)
    field_simp
    ring_nf
    simp [show z^6 = (z^2)^3 by ring, hsq]
    norm_num
  rw [h, le_div_iff₀ (by positivity)]
  linarith only [pi_lt_d4]

theorem long_moment :
    IntegrableOn (fun u => abelDensity 1 u * abelQ u) (Ioo 1 (5/3)) ∧
    0.93 / 3 ≤ ∫ u in Ioo 1 (5/3), abelDensity 1 u * abelQ u := by
  obtain ⟨hi, he⟩ := abel_moment (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (1:ℝ) ≤ 5/3) (by norm_num)
  refine ⟨hi, ?_⟩
  rw [he]
  have h : qPrimitive 1 (5/3) = 76 / (45 * √3 * π) := by
    unfold qPrimitive
    dsimp only
    rw [show 5/(3:ℝ)-1 = 2/3 by norm_num, show (1:ℝ)+1 = 2 by norm_num]
    generalize hz : √((2:ℝ)/3) = z
    have hsq : z^2 = 2/3 := hz ▸ sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3)
    have hprod : √2 * z * √3 = 2 := by
      rw [← hz, sqrt_div (by norm_num)]
      field_simp
      rw [sq_sqrt (by norm_num)]
    rw [show z^3 = z*(2/3) by rw [← hsq]; ring,
      show z^5 = z*(2/3)^2 by rw [← hsq]; ring]
    field_simp
    linarith only [hprod]
  rw [h, le_div_iff₀ (by positivity)]
  have hs : √3 ≤ 1.733 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  linarith only [mul_le_mul hs pi_lt_d4.le pi_pos.le (by norm_num)]

end AbelIntegrals

section AbelShort

open Real

/-- The two weight factors after applying Jensen's inequality. -/
noncomputable def abelWeight (c J : ℝ) : ℝ :=
  1 - c * J ^ (3 / 4 : ℝ) - 0.001 * J ^ 2

private lemma power_tangent {J : ℝ} (hj : 0 ≤ J) :
    J ^ (3 / 4 : ℝ) ≤ 0.7 * J + 0.308 := by
  let z := J ^ (1 / 4 : ℝ)
  have hz : 0 ≤ z := by unfold z; positivity
  have h₃ : z ^ 3 = J ^ (3 / 4 : ℝ) := by
    unfold z
    rw [← rpow_mul_natCast hj]
    norm_num
  have h₄ : z ^ 4 = J := by
    unfold z
    rw [← rpow_mul_natCast hj]
    norm_num
  rw [← h₃]
  linarith only [h₄, mul_nonneg (sq_nonneg (z - 15 / 14))
    (show 0 ≤ 0.7 * z ^ 2 + z / 2 + 15 / 56 by positivity)]

/-- On this interval the two factors differ by at most a third of the smaller.
Cubing gives a linear lower bound for their weighted geometric mean. -/
private lemma weight_lower {J : ℝ} (hj : 4/3 ≤ J) (hk : J ≤ 11/4) :
    1 - 0.2799 * (0.7 * J + 0.308) - 0.001 * J ^ 2 ≤
      abelWeight 0.294 J ^ (2/3 : ℝ) * abelWeight 0.247 J ^ (1/3 : ℝ) := by
  let a := abelWeight 0.294 J
  let d := 0.047 * J ^ (3/4 : ℝ)
  have hj₀ : 0 ≤ J := by linarith
  have ht := power_tangent hj₀
  have hd : 0 ≤ d := by unfold d; positivity
  have hda : 3 * d ≤ a := by
    unfold d a abelWeight
    linarith only [ht, hk, pow_le_pow_left₀ hj₀ hk 2]
  have ha : 0 ≤ a := by linarith
  have he : abelWeight 0.247 J = a + d := by unfold a d abelWeight; ring
  rw [he]
  refine le_trans (b := a + 0.3 * d) ?_ ?_
  · unfold a d abelWeight
    linarith only [ht]
  · refine le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity) ?_
    change (a + 0.3 * d) ^ 3 ≤ (a ^ (2/3 : ℝ) * (a + d) ^ (1/3 : ℝ)) ^ 3
    rw [mul_pow, ← rpow_mul_natCast ha, ← rpow_mul_natCast (add_nonneg ha hd)]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hda (sq_nonneg d),
      mul_le_mul_of_nonneg_right hda (mul_nonneg ha hd), mul_nonneg (sq_nonneg a) hd]

private lemma short_left : exp (-(0.859 * (4/3))) ≤ 0.3185 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), ← div_le_iff₀' (by norm_num : (0:ℝ) < 0.3185)]
  apply (log_le_iff_le_exp (by norm_num)).mp
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < (1 / 0.3185) / 3 by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at h
  linarith only [h, log_three_lt_d9]

private lemma short_right : exp (-(0.859 * (11/4))) ≤ 0.1 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h : 10 ≤ exp (0.859 * (11/4)) := by
    rw [← log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10), log_ten_eq]
    linarith only [log_two_lt_d9, log_five_lt_d9]
  linarith

/-- Divide the short-interval Abel test by its leading exponential. Use the
chord of the decreasing exponential and those of the quadratic and cubic. -/
theorem abel_short {J : ℝ} (hj : 4/3 ≤ J) (hk : J ≤ 11/4)
    (htest : exp (0.859*J) * abelWeight 0.294 J ^ (2/3 : ℝ) *
      abelWeight 0.247 J ^ (1/3 : ℝ) ≤ 2 + exp (0.8 + 1.02*J) * (0.116*J)^3) : False := by
  let a := (11/4 - J) / (11/4 - 4/3)
  let b := (J - 4/3) / (11/4 - 4/3)
  have ha : 0 ≤ a := by unfold a; exact div_nonneg (by linarith) (by norm_num)
  have hb : 0 ≤ b := by unfold b; exact div_nonneg (by linarith) (by norm_num)
  have hchord : exp (-(0.859*J)) ≤ a * 0.3185 + b * 0.1 := calc
    _ = exp (a * (-(0.859 * (4/3))) + b * (-(0.859 * (11/4)))) := by unfold a b; ring_nf
    _ ≤ a * exp (-(0.859 * (4/3))) + b * exp (-(0.859 * (11/4))) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb (by unfold a b; ring)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left short_left ha)
      (mul_le_mul_of_nonneg_left short_right hb)
  have h₃ : exp (-(0.859*J) + (0.8 + 1.02*J)) ≤ 3.5 := by
    rw [← le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3.5)]
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3.5 by norm_num)
    rw [log_div (by norm_num) (by norm_num), log_four_eq] at h
    linarith only [hk, h, log_two_gt_d9]
  have ht := mul_le_mul_of_nonneg_left htest (exp_pos (-(0.859*J))).le
  rw [← mul_assoc, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul,
    mul_add, ← mul_assoc _ (exp _) _, ← exp_add] at ht
  have hj₀ : 0 ≤ J := by linarith
  have hc := mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hk)
  unfold a b at hchord
  have hbound := ht.trans (add_le_add (mul_le_mul_of_nonneg_right hchord (by norm_num))
    (mul_le_mul_of_nonneg_right h₃ (by positivity)))
  have hfinal := (weight_lower hj hk).trans hbound
  ring_nf at hfinal
  linarith only [hj, hk, hfinal, hc, mul_nonneg hc hj₀]

end AbelShort

section AbelJensen

open Real MeasureTheory Set

variable {η L J : ℝ} {w p : ℝ → ℝ}

/-- Integrate the affine minorant consisting of the constant term, the
term proportional to Q and the adjustment on the part below one. -/
private lemma affine_test {a b c : ℝ} {f : ℝ → ℝ} (hL : 1 ≤ L)
    (hd : IntegrableOn (abelDensity η) (Ioo η L))
    (hq : IntegrableOn (fun u => abelDensity η u * abelQ u) (Ioo η L))
    (hf : IntegrableOn f (Ioo η L)) (ht : (∫ u in Ioo η L, f u) ≤ 1)
    (h : ∀ u ∈ Ioo η L, a * (abelDensity η u * abelQ u) + b * abelDensity η u +
      c * (Ioo η 1).indicator (abelDensity η) u ≤ f u) :
    a * (∫ u in Ioo η L, abelDensity η u * abelQ u) + b * (∫ u in Ioo η L, abelDensity η u) +
      c * (∫ u in Ioo η 1, abelDensity η u) ≤ 1 := by
  have ha := hq.const_mul a
  have hb := hd.const_mul b
  have hc := ((show Integrable (abelDensity η) (volume.restrict (Ioo η L)) from hd).indicator
    (s := Ioo η 1) measurableSet_Ioo).const_mul c
  have hh := (integral_mono_ae ((ha.add hb).add hc) hf
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall h))).trans ht
  rw [integral_add' (ha.add hb) hc, integral_add' ha hb, integral_const_mul, integral_const_mul, integral_const_mul,
    setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right
      (Ioo_subset_Ioo_right hL)] at hh
  exact hh

private lemma tangent {t u a : ℝ} (ha : 0 < a) :
    exp t * (1 + (u + log a - t)) ≤ exp u * a := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (u + log a - t)) (exp_pos t).le
  rw [← exp_add, add_sub_cancel, exp_add, exp_log ha] at h
  rwa [add_comm (1 : ℝ)]

/-- Apply the tangent inequality at the lower bound for the mean
logarithm. The two constant weights change at u = 1. -/
private lemma abel_jensen {M μ l a b E : ℝ}
    (hη : 0 ≤ η) (hL : 1 ≤ L) (hηL : η ≤ L) (hJ : 0 ≤ J)
    (ha : 0 < a) (hb : 0 < b)
    (hm : (∫ u in Ioo η L, abelDensity η u) = M)
    (hleft : (∫ u in Ioo η 1, abelDensity η u) = l * M)
    (hQ : IntegrableOn (fun u => abelDensity η u * abelQ u) (Ioo η L) ∧
      μ * M ≤ ∫ u in Ioo η L, abelDensity η u * abelQ u)
    (hi : IntegrableOn (fun u => abelDensity η u * (exp (w u) * p u)) (Ioo η L))
    (ht : (∫ u in Ioo η L, abelDensity η u * (exp (w u) * p u)) ≤ 1)
    (hw : ∀ u ∈ Ioo η L, J * abelQ u ≤ w u)
    (hp : ∀ u ∈ Ioo η L,
      exp (w u) * (if 1 ≤ u then b else a) - E ≤ exp (w u) * p u) :
    M * (exp (μ*J + l*log a + (1-l)*log b) - E) ≤ 1 := by
  let t := μ*J + l*log a + (1-l)*log b
  have htest := affine_test (a := exp t * J) (b := exp t * (1 + log b - t) - E)
    (c := exp t * (log a - log b)) hL (abel_mass hη hηL).1 hQ.1 hi ht
  have hh : ∀ u ∈ Ioo η L,
      (exp t * J) * (abelDensity η u * abelQ u) +
      (exp t * (1 + log b - t) - E) * abelDensity η u +
      (exp t * (log a - log b)) * (Ioo η 1).indicator (abelDensity η) u ≤
        abelDensity η u * (exp (w u) * p u) := by
    intro u hu
    have hdu : 0 ≤ abelDensity η u := by
      have := hη.trans_lt hu.1
      unfold abelDensity
      positivity
    have hmin (x : ℝ) (hx : 0 < x) :
        abelDensity η u * (exp t * (1 + (J * abelQ u + log x - t)) - E) ≤
          abelDensity η u * (exp (w u) * x - E) := by
      apply mul_le_mul_of_nonneg_left _ hdu
      apply sub_le_sub_right
      exact (tangent hx).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hw u hu)) hx.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp u hu) hdu)
    split_ifs with h
    · rw [indicator_of_notMem (show u ∉ Ioo η 1 from fun hu => (not_lt.mpr h) hu.2)]
      linarith only [hmin b hb]
    · rw [indicator_of_mem (show u ∈ Ioo η 1 from ⟨hu.1, lt_of_not_ge h⟩)]
      linarith only [hmin a ha]
  have h := htest hh
  rw [hm, hleft] at h
  have h' := mul_le_mul_of_nonneg_left hQ.2 (show 0 ≤ exp t * J by positivity)
  unfold t at h h'
  linarith only [h, h']

private lemma weight_pos {c : ℝ} (hc : c ≤ 0.294) (hj : 4/3 ≤ J) (hk : J ≤ 11/4) :
    0 < abelWeight c J := by
  have hJ : 0 < J := by linarith
  have hpow : J ^ (3/4 : ℝ) ≤ 2.2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
    rw [← rpow_mul_natCast hJ.le, show (3/4 : ℝ) * (↑(4:ℕ)) = (↑(3:ℕ)) by norm_num,
      rpow_natCast]
    linarith only [pow_le_pow_left₀ hJ.le hk 3]
  unfold abelWeight
  linarith only [mul_le_mul hc hpow (by positivity) (by norm_num), pow_le_pow_left₀ hJ.le hk 2]

/-- The weighted tangent bound on (1/2,2) gives the short-interval
contradiction after separating the two portions at u = 1. -/
theorem abel_short_jensen (hj : 4/3 ≤ J) (hk : J ≤ 11/4)
    (hi : IntegrableOn (fun u => abelDensity (1/2) u * (exp (w u) * p u)) (Ioo (1/2) 2))
    (ht : (∫ u in Ioo (1/2) 2, abelDensity (1/2) u * (exp (w u) * p u)) ≤ 1)
    (hw : ∀ u ∈ Ioo (1/2) 2, J * abelQ u ≤ w u)
    (hp : ∀ u ∈ Ioo (1/2) 2,
      abelWeight (if 1 ≤ u then 0.247 else 0.294) J -
        exp (0.8 + 1.02 * J - w u) * (0.116 * J)^3 ≤ p u) : False := by
  let a := abelWeight 0.294 J
  let b := abelWeight 0.247 J
  let E := exp (0.8 + 1.02 * J) * (0.116 * J)^3
  have ha : 0 < a := weight_pos le_rfl hj hk
  have hb : 0 < b := weight_pos (by norm_num) hj hk
  have hleft : (∫ u in Ioo (1/2) 1, abelDensity (1/2) u) = 2/3 * (1/2) := by
    rw [short_left_mass]; norm_num
  have ht' (u : ℝ) (hu : u ∈ Ioo (1/2) 2) :
      exp (w u) * (if 1 ≤ u then b else a) - E ≤ exp (w u) * p u := by
    have h := mul_le_mul_of_nonneg_left (hp u hu) (exp_pos (w u)).le
    rw [mul_sub, ← mul_assoc, ← exp_add, add_sub_cancel] at h
    split_ifs at h ⊢ <;> exact h
  have hQ := short_moment
  rw [show (0.859:ℝ)/2 = 0.859 * (1/2) by ring] at hQ
  have h := abel_jensen (by norm_num) (by norm_num) (by norm_num) (by linarith : 0 ≤ J)
    ha hb short_mass hleft hQ hi ht hw ht'
  rw [show (1:ℝ) - 2/3 = 1/3 by norm_num, exp_add, exp_add, mul_comm (2/3 : ℝ),
    mul_comm (1/3 : ℝ), ← rpow_def_of_pos ha, ← rpow_def_of_pos hb] at h
  apply abel_short hj hk
  unfold a b E at h
  linarith only [h]

/-- On (1,5/3) there is just one lower weight. -/
theorem abel_long_jensen {V : ℝ} (hJ : 0 ≤ J)
    (hi : IntegrableOn (fun u => abelDensity 1 u * (exp (w u) * p u)) (Ioo 1 (5/3)))
    (ht : (∫ u in Ioo 1 (5/3), abelDensity 1 u * (exp (w u) * p u)) ≤ 1)
    (hw : ∀ u ∈ Ioo 1 (5/3), J * abelQ u ≤ w u)
    (hp : ∀ u ∈ Ioo 1 (5/3), 1 - √V ≤ p u) :
    1 ≤ √V + 3 * exp (-0.93 * J) := by
  rcases le_or_gt 1 (√V) with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hleft : (∫ u in Ioo 1 1, abelDensity 1 u) = 0 * (1/3) := by simp
  have hQ := long_moment
  rw [show (0.93:ℝ)/3 = 0.93 * (1/3) by ring] at hQ
  have ht' (u : ℝ) (hu : u ∈ Ioo 1 (5/3)) :
      exp (w u) * (if 1 ≤ u then 1 - √V else 1 - √V) - 0 ≤ exp (w u) * p u := by
    rw [if_pos hu.1.le, sub_zero]
    exact mul_le_mul_of_nonneg_left (hp u hu) (exp_pos _).le
  have hh := abel_jensen (by norm_num) (by norm_num) (by norm_num) hJ
    (sub_pos.mpr h) (sub_pos.mpr h) long_mass hleft hQ hi ht hw ht'
  rw [zero_mul, add_zero, sub_zero, sub_zero, one_mul, exp_add, exp_log (sub_pos.mpr h)] at hh
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, ← sub_le_iff_le_add', le_div_iff₀ (exp_pos _)]
  linarith only [hh]

end AbelJensen

section AbelTail

open MeasureTheory ProbabilityTheory NLAlib Real Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)

include hn hnm hi hiso hsg

private lemma short_loss_bound (hs : 0 < s)
    (hp : exp (-(s^2)/2) < μ.real (exceeds A s))
    (hr : 0.61 < edgeRatio m n s)
    (hb : (1-edgeRatio m n s^2)^2 < 1 - exp (-(s^2)/2))
    (hj : 4/3 ≤ displacement s (edgeRatio m n s)) (hk : displacement s (edgeRatio m n s) ≤ 11/4)
    {u : ℝ} (hu : 1/2 ≤ u) :
    let r := edgeRatio m n s
    let J := displacement s r
    let w := abelW m n r ((√m+√n+s)^2) u
    let L := fun ω => abelL (r^u) (A ω)
    abelWeight (if 1 ≤ u then 0.247 else 0.294) J -
      exp (0.8+1.02*J-w) * (0.116*J)^3 ≤ (∫ ω in exceeds A s, L ω ∂μ) / (∫ ω, L ω ∂μ) := by
  intro r J w L
  obtain ⟨hr₀,hr',_⟩ := edgeRatio_spec hn hnm hs
  have hg := rpow_pos_of_pos hr₀ u
  have hg' := rpow_lt_one hr₀.le hr' (show 0 < u by linarith)
  obtain ⟨hr₁,_,hq,_⟩ := abel_short_range hs hr hr' hb hk
  have hI := abel_rate_upper hn hnm hs hr₁
  have hD := abel_short_loss hs hr hr' hb hj hk hu
  have hq₀ : 0 ≤ 1 - exp (-(s^2)/2) := (sq_nonneg _).trans hb.le
  have hJ : 0 < J := lt_of_lt_of_le (by norm_num) hj
  have hq' : (1 - exp (-(s^2)/2)) ^ (3/2:ℝ) ≤ (0.116 * J)^3 := by
    refine (rpow_le_rpow hq₀ hq (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
    change ((0.116 * J)^2) ^ (3/2:ℝ) = _
    rw [← rpow_natCast_mul (by positivity)]
    norm_num
  refine le_trans ?_ (abel_loss hn hnm hi hiso hsg hs hp hg hg')
  refine sub_le_sub ?_ (mul_le_mul (exp_le_exp.mpr (sub_le_sub (add_le_add le_rfl hI) le_rfl))
    hq' (by positivity) (exp_pos _).le)
  unfold abelWeight J r
  linarith only [hD]

/-- The two spherical comparisons exclude every violation with J ≥ 4/3. -/
theorem upper_abel (hs : 0 < s) (hs' : s ≤ 1)
    (hj : 4/3 ≤ displacement s (edgeRatio m n s)) :
    (μ {ω | singularValues (A ω) 0 ≥ √m + √n + s}).toReal ≤ exp (-(s^2)/2) := by
  change μ.real (exceeds A s) ≤ _
  by_contra! hp
  let r := edgeRatio m n s
  let J := displacement s r
  obtain ⟨hr₀, hr', _⟩ := edgeRatio_spec hn hnm hs
  obtain ⟨hb, hr, ht⟩ := necessary_small hn hnm hi hiso hsg hs hs' hp
  rcases le_total J (11/4) with hk | hk
  · obtain ⟨p, hpi, hp₀, hpc⟩ := abel_criterion hn hnm hi hiso hsg hs hr
      (η := 1/2) (L := 2) le_rfl le_rfl
    refine abel_short_jensen hj hk hpi hp₀ (fun u hu =>
      abel_exponent hn hnm hs hs' (by linarith [hu.1]) hu.2.le) ?_
    exact fun u hu => (short_loss_bound hn hnm hi hiso hsg hs hp hr hb hj hk hu.1.le).trans (hpc u hu)
  · obtain ⟨p, hpi, hp₀, hpc⟩ := abel_criterion hn hnm hi hiso hsg hs hr
      (η := 1) (L := 5/3) (by norm_num) (by norm_num)
    apply abel_long_rate hs hs' hr hr' hb hk (ht (by unfold J r at hk; linarith))
    refine abel_long_jensen (by linarith : 0 ≤ displacement s (edgeRatio m n s)) hpi hp₀
      (fun u hu => abel_exponent hn hnm hs hs' (by linarith [hu.1]) (by linarith [hu.2])) ?_
    intro u hu
    have hgr := (rpow_le_rpow_of_exponent_ge hr₀ hr'.le hu.1.le).trans_eq (rpow_one _)
    exact (abel_loss_long hn hnm hi hiso hsg hs hp (rpow_pos_of_pos hr₀ u) hgr).trans (hpc u hu)

end AbelTail

end SubGaussian.UpperTails
