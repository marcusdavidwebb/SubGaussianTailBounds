import SingularValueBounds.QuadraticForms.ScalarMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Higher directional moments with the second moment retained. -/
open Real MeasureTheory ProbabilityTheory
namespace SingularValueBounds.KL.GeneralUpper

private lemma power_tilt {k : ℕ} (hk : 0 < k) {a r : ℝ}
    (ha : (k:ℝ)+1 ≤ a) (hr : 0 ≤ r) :
    (a-1)*r^(k+1) ≤ k * exp (2*a*(√r-1)) + (a-1-k)*r := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rcases hr.eq_or_lt with h0|h0
  · subst r
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero]
    positivity
  have hb := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ r^k-1 by linarith [pow_nonneg hr k])
    (show 1 ≤ (a-1)/k by rw [le_div_iff₀ hk']; linarith)
  rw [show 1+(r^k-1)=r^k by ring, ← Real.rpow_natCast_mul hr,
    mul_div_cancel₀ _ hk'.ne'] at hb
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ k*r by positivity)
  have he : r^a ≤ exp (2*a*(√r-1)) := by
    rw [Real.rpow_def_of_pos h0]
    apply Real.exp_le_exp.mpr
    have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h0)
    rw [Real.log_sqrt hr] at hl
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ a by linarith)]
  have hh : r*r^(a-1) = r^a := by
    rw [show r^a = r^((a-1:ℝ)+1) by ring_nf, Real.rpow_add h0, Real.rpow_one, mul_comm]
  rw [pow_succ]
  field_simp at hc
  linarith only [mul_le_mul_of_nonneg_left hc hr, congrArg (fun x : ℝ => (k:ℝ)*x) hh, mul_le_mul_of_nonneg_left he hk'.le]

private lemma power_cosh {k : ℕ} (hk : 0 < k) {K a : ℝ}
    (hK : 0 < K) (ha : (k:ℝ)+1 ≤ a) (x : ℝ) :
    (a-1)*(x^(2*(k+1))/(2*a*K^2)^(k+1)) ≤
      (2*k*exp (-(2*a)))*cosh (√(2*a)/K*x) + (a-1-k)*(x^2/(2*a*K^2)) := by
  have ha' : 0 < a := by linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have h := power_tilt hk ha (show 0 ≤ x^2/(2*a*K^2) by positivity)
  rw [pow_mul, ← div_pow]
  apply h.trans
  apply add_le_add_left
  have hroot : 2*a*√(x^2/(2*a*K^2)) = |√(2*a)/K*x| := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hK.le, abs_mul, abs_of_pos (show 0 < √(2*a)/K by positivity)]
    field_simp
    rw [Real.sq_sqrt (by positivity), mul_comm]
  rw [mul_sub, hroot, mul_one, Real.exp_sub, Real.exp_neg, Real.cosh_eq]
  have hl (t : ℝ) : exp |t| ≤ exp t + exp (-t) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
      linarith [Real.exp_pos (-t)]
    · rw [abs_of_nonpos h]
      linarith [Real.exp_pos t]
  field_simp
  exact hl _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

set_option maxHeartbeats 800000 in
theorem tilted_moment {Y : Ω → ℝ} {K : ℝ}
    (h : HasSubgaussianMGF Y ⟨K^2,sq_nonneg K⟩ μ)
    (hK : 0 < K) (hmean : (∫ ω, Y ω ^ 2 ∂μ) = 1)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : (k:ℝ)+1 ≤ a) :
    (a-1)*((∫ ω, Y ω^(2*(k+1)) ∂μ)/(2*a*K^2)^(k+1)) ≤
      2*k*exp (-a) + (a-1-k)/(2*a*K^2) := by
  have ha' : 0 < a := by linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have hi : ∀ n : ℕ, Integrable (fun ω => Y ω ^ n) μ :=
    fun n => integrable_pow_of_integrable_exp_mul (by norm_num : (1:ℝ) ≠ 0)
      (h.integrable_exp_mul 1) (h.integrable_exp_mul (-1)) n
  let t := √(2*a)/K
  have h₁ := (scalar_cosh_integrable h.integrable_exp_mul t).const_mul
    (2*k*exp (-(2*a)))
  have h₂ := ((hi 2).div_const (2*a*K^2)).const_mul (a-1-k)
  have h₃ := ((hi (2*(k+1))).div_const ((2*a*K^2)^(k+1))).const_mul (a-1)
  have h₄ := integral_mono h₃ (h₁.add h₂) (fun ω => power_cosh hk hK ha (Y ω))
  rw [integral_const_mul, integral_div, integral_add' h₁ h₂, integral_const_mul,
    integral_const_mul, integral_div, hmean] at h₄
  have h₅ := scalar_cosh_upper h t
  rw [show K^2*t^2/2=a by unfold t; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp] at h₅
  refine h₄.trans (le_trans (add_le_add
    (mul_le_mul_of_nonneg_left h₅ (by positivity)) le_rfl) (le_of_eq ?_))
  rw [mul_assoc (2*k:ℝ), ← exp_add, show -(2*a)+a = -a by ring]
  ring

end SingularValueBounds.KL.GeneralUpper
