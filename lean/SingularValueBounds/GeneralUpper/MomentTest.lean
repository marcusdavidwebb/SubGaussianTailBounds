import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import SingularValueBounds.KL.Weighted.Entropy

/-!
# A moment test for the positive shift

We combine the exponential tangent and the power tangent pointwise.
After cancellation only the given moments and one exponential need
integrating. In particular no logarithms are integrated at atoms of zero.
-/
open MeasureTheory Real
namespace SingularValueBounds.KL.GeneralUpper

private lemma power_tangent {j : ℕ} {u y : ℝ} (hu : 0 ≤ u) (hy : 0 < y) :
    (j : ℝ) * (u / y - 1) ≤ (u / y) ^ j - 1 := by
  have h := one_add_mul_le_pow
    (show -2 ≤ u / y - 1 by linarith [div_nonneg hu hy.le]) j
  rw [show 1 + (u / y - 1) = u / y by ring] at h
  linarith

private lemma shift_power {j : ℕ} (hj : 0 < j) {x u d q z : ℝ}
    (hx : 0 < x) (hu : 0 ≤ u) (hd : 0 < d) (hq : 0 < q)
    (hcomp : q * (x-u) ≤ x*z) :
    q * (1-d) * x^j ≤ x^j * z + q*d/j * (u^j/d^j - x^j) := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have h := mul_le_mul_of_nonneg_left (power_tangent (j:=j) hu (mul_pos hd hx))
    (show 0 ≤ q*d/j * x^j by positivity)
  have h' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hx).mpr
    (show q*(x-u) ≤ z*x by linarith)) (pow_nonneg hx.le j)
  rw [div_pow, mul_pow] at h
  convert! (add_le_add h h') using 1
  · field_simp
    ring
  · field_simp
    ring

private lemma entropy_power {j v : ℕ} (hv : 0 < v) {x T H C : ℝ}
    (hx : 0 < x) (hT : 0 < T) (hH : 0 < H) (hC : 0 < C) (z : ℝ) :
    x^j*z ≤ (log C - log T + (j:ℝ)/v*(log H-log T)) * x^j +
      (T/C * exp z - x^j) + (j:ℝ)/v * (T/H * x^(j+v) - x^j) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have ha := mul_le_mul_log_sub_add_exp (w := x^j) (z := z - log C + log T)
    (by positivity)
  rw [log_pow, exp_add, exp_sub, exp_log hC, exp_log hT] at ha
  have hb := Real.log_le_sub_one_of_pos (show 0 < T/H * x^v by positivity)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hT.ne' hH.ne',
    Real.log_pow] at hb
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ (j : ℝ)/v * x^j by positivity)
  rw [pow_add]
  field_simp at ha hc ⊢
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ (v:ℝ) * H by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ x^j * C by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

set_option maxHeartbeats 1200000 in
theorem moment_test {j v : ℕ} (hj : 0 < j) (hv : 0 < v)
    {T H C q d : ℝ} (hT : 0 < T) (hH : 0 < H) (hC : 0 < C) (hq : 0 < q) (hd : 0 < d)
    {X U Z : Ω → ℝ} (hx : ∀ ω, 0 ≤ X ω) (hu : ∀ ω, 0 ≤ U ω)
    (hcomp : ∀ ω, q * (X ω - U ω) ≤ X ω * Z ω)
    (hxj : Integrable (fun ω => X ω ^ j) μ)
    (huj : Integrable (fun ω => U ω ^ j) μ)
    (huj' : (∫ ω, U ω ^ j ∂μ) ≤ d^j*T)
    (hxv : Integrable (fun ω => X ω ^ (j+v)) μ)
    (hxv' : (∫ ω, X ω ^ (j+v) ∂μ) ≤ H)
    (he : Integrable (fun ω => exp (Z ω)) μ)
    (he' : (∫ ω, exp (Z ω) ∂μ) ≤ C)
    (htest : log C - log T + (j:ℝ)/v*(log H-log T) ≤ q * (1-d)) :
    (∫ ω, X ω ^ j ∂μ) ≤ T := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have h := integral_nonneg_of_ae (μ := μ) (f := fun ω =>
    (T/C * exp (Z ω) - X ω^j) + (j:ℝ)/v * (T/H * X ω^(j+v) - X ω^j)
      + q*d/j * (U ω^j/d^j - X ω^j)) (by
    filter_upwards with ω
    simp only [Pi.zero_apply]
    rcases (hx ω).eq_or_lt with h0|h0
    · rw [← h0, zero_pow hj.ne', zero_pow (by omega : j+v ≠ 0)]
      have := hu ω
      simp only [sub_zero, mul_zero]
      positivity
    have h1 := shift_power hj h0 (hu ω) hd hq (hcomp ω)
    have h2 := entropy_power (j:=j) hv h0 hT hH hC (Z ω)
    linarith only [h1, h2, mul_le_mul_of_nonneg_right htest (pow_nonneg h0.le j)])
  have h₁ := (he.const_mul (T/C)).sub hxj
  have h₂ := ((hxv.const_mul (T/H)).sub hxj).const_mul ((j:ℝ)/v)
  have h₃ := ((huj.div_const (d^j)).sub hxj).const_mul (q*d/j)
  simp only [Pi.sub_def] at h₁ h₂ h₃
  have h₄ := h₁.add h₂
  simp only [Pi.add_def] at h₄
  rw [integral_add h₄ h₃, integral_add h₁ h₂,
    integral_sub (he.const_mul _) hxj, integral_const_mul, integral_const_mul,
    integral_sub (hxv.const_mul _) hxj, integral_const_mul, integral_const_mul,
    integral_sub (huj.div_const _) hxj, integral_div] at h
  have hb₁ : T/C * (∫ ω, exp (Z ω) ∂μ) ≤ T := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    exact mul_le_mul_of_nonneg_left he' hT.le
  have hb₂ : T/H * (∫ ω, X ω ^ (j+v) ∂μ) ≤ T := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hH]
    exact mul_le_mul_of_nonneg_left hxv' hT.le
  have hb₃ : (∫ ω, U ω ^ j ∂μ) / d^j ≤ T :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  by_contra! hh
  linarith only [h, hb₁, hh,
    mul_neg_of_pos_of_neg (show 0 < (j:ℝ)/v by positivity) (sub_neg.mpr (hb₂.trans_lt hh)),
    mul_neg_of_pos_of_neg (show 0 < q*d/j by positivity) (sub_neg.mpr (hb₃.trans_lt hh))]

/-- A rational witness for eliminating the scale of the resolvent.
Choosing `h` near the optimum needs no square roots in the proof. -/
theorem scale_test {N Y h x : ℝ} (hN : 0 ≤ N) (hx : 0 < x) (hh : N*h^2 ≤ Y) :
    N*(2*h-h^2/2) ≤ N*log (1+1/x) + Y*x := by
  let u := 1 / (2*x+1)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u < 1 := by
    dsimp [u]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have heq : (1+u)/(1-u) = 1+1/x := by
    rw [div_eq_iff (sub_pos.mpr hu').ne']
    dsimp [u]
    field_simp
    ring
  have hlog := Real.sum_range_le_log_div hu hu' 1
  rw [heq] at hlog
  norm_num at hlog
  have hsq : 2*h-h^2/2 ≤ 2*u + h^2*x := by
    dsimp [u]
    field_simp
    linarith only [sq_nonneg ((2*x+1)*h-2)]
  rw [one_div]
  linarith only [mul_le_mul_of_nonneg_left hsq hN,
    mul_le_mul_of_nonneg_left hlog hN, mul_le_mul_of_nonneg_right hh hx.le]

end SingularValueBounds.KL.GeneralUpper
