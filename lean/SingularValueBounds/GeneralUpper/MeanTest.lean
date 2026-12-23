import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A comparison of two exponentially weighted means

An integrating factor is applied to the pointwise comparison, before
integration over the row. Only the endpoint integrals are required.
-/
open MeasureTheory Real Set
namespace SingularValueBounds.KL.GeneralUpper

set_option maxHeartbeats 800000 in
private lemma mean_pointwise {x u z w : ℝ}
    (hu : 0 ≤ u) (hw : 0 < w) (hc : w * (x-u) ≤ x*z) :
    w*exp w * (x-u) + (exp w-1-w) * (u-u*exp z) ≤ w*(x*exp z-u) := by
  let F (v : ℝ) := w*x*exp ((z-w)*v) -
    u*exp (-w*v)*(w+(v*w+1)*(exp z-1))
  have hmono : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold F; fun_prop)
      (by unfold F; fun_prop)
    intro v hv
    obtain ⟨hv₀,hv₁⟩ := interior_subset hv
    have ht := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ z)
      (sub_nonneg.mpr hv₁) hv₀ (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at ht
    have hd : HasDerivAt F (w*exp (-w*v) *
        (x*(z-w)*exp (v*z) + w*u*(1+v*(exp z-1)))) v := by
      have hid := hasDerivAt_id' v
      have h := (((hid.const_mul (z-w)).exp.const_mul (w*x)).sub
        ((((hid.const_mul (-w)).exp).const_mul u).mul
          ((((hid.mul_const w).add_const 1).mul_const (exp z-1)).const_add w)))
      convert! h using 1
      rw [show (z-w)*v = -w*v + v*z by ring, exp_add]
      ring
    rw [hd.deriv]
    apply mul_nonneg (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hc (Real.exp_nonneg (v*z)),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ w*u by positivity)]
  have h := mul_le_mul_of_nonneg_right
    (hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
    (exp_nonneg w)
  simp only [F, mul_zero, zero_mul, zero_add, exp_zero, mul_one, one_mul,
    exp_sub, exp_neg] at h
  field_simp at h
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem mean_test {X U Z : Ω → ℝ} {w p A B : ℝ}
    (hw : 0 < w) (hu : ∀ ω, 0 ≤ U ω)
    (hc : ∀ ω, w * (X ω - U ω) ≤ X ω*Z ω)
    (hx : Integrable X μ) (hU : Integrable U μ) (hp : (∫ ω, U ω ∂μ) = p)
    (hue : Integrable (fun ω => U ω*exp (Z ω)) μ)
    (ha : (∫ ω, U ω*exp (Z ω) ∂μ) ≤ A)
    (hxe : Integrable (fun ω => X ω*exp (Z ω)) μ)
    (hb : (∫ ω, X ω*exp (Z ω) ∂μ) ≤ B)
    (htest : w*(B-p) ≤ (exp w-1-w)*(p-A)) :
    (∫ ω, X ω ∂μ) ≤ p := by
  have h := integral_mono (((hx.sub hU).const_mul (w*exp w)).add
    ((hU.sub hue).const_mul (exp w-1-w))) ((hxe.sub hU).const_mul w)
    (fun ω => mean_pointwise (hu ω) hw (hc ω))
  simp only [Pi.add_def, Pi.sub_def] at h
  have hl := (hx.sub hU).const_mul (w*exp w)
  have hr := (hU.sub hue).const_mul (exp w-1-w)
  simp only [Pi.sub_def] at hl hr
  rw [integral_add hl hr, integral_const_mul, integral_sub hx hU,
    integral_const_mul, integral_sub hU hue, integral_const_mul, integral_sub hxe hU, hp] at h
  have h₀ : 0 ≤ exp w-1-w := by linarith [add_one_le_exp w]
  apply (mul_le_mul_iff_right₀ (show 0 < w*exp w by positivity)).mp
  linarith only [h, htest, mul_le_mul_of_nonneg_left ha h₀, mul_le_mul_of_nonneg_left hb hw.le]

end SingularValueBounds.KL.GeneralUpper
