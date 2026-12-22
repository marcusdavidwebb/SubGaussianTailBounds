import SingularValueBounds.TraceBarrier.Correction
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The remaining contribution of a horizontal layer of the spectral profile. -/

open Set Filter
open scoped Topology

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

private lemma positiveSquare_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0)^2) (2*max x 0) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    simp [max_eq_right hy.le]
  · subst x
    rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
    have h : Tendsto (fun y : ℝ => max y 0) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun y : ℝ => max y 0) 0 :=
        (continuous_id.max continuous_const :
          Continuous (fun x : ℝ => max x 0)).continuousAt
      have hlim := hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ) (a := (0:ℝ)))
      simpa only [max_self] using hlim
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := hy
    by_cases hpos : 0 ≤ y
    · simp only [max_eq_left hpos, max_self, zero_pow (by decide : 2 ≠ 0), sub_zero]
      field_simp
    · simp [max_eq_right (le_of_not_ge hpos)]
  · rw [max_eq_left hx.le]
    have hd : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa using! (hasDerivAt_id x).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp [max_eq_left hy.le]

/-- Unspent contribution for cutoff y and coefficient g at positive trace coordinate z.
It is the tail integral of z ↦ min(y,g/z)^2. -/
def layerRemainder (g y z : ℝ) : ℝ := (g^2 - (max (g-y*z) 0)^2)/z

lemma layerRemainder_antideriv {g y z : ℝ} (hz : 0 < z) :
    HasDerivAt (layerRemainder g y) (-(min y (g/z))^2) z := by
  have ha : HasDerivAt (fun q : ℝ => g - y*q) (-y) z := by
    simpa only [id_eq, mul_one, zero_sub] using!
      (hasDerivAt_const z g).sub ((hasDerivAt_id z).const_mul y)
  have hb := (positiveSquare_hasDerivAt (g-y*z)).comp z ha
  have hc := ((hasDerivAt_const z (g^2)).sub hb).div (hasDerivAt_id z) hz.ne'
  have he : (0 - 2*max (g-y*z) 0 * -y) * z - (g^2-(max (g-y*z) 0)^2)*1 =
      -(min y (g/z))^2 * z^2 := by
    by_cases h : y*z ≤ g
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left ((le_div_iff₀ hz).mpr h)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),
          min_eq_right ((div_le_iff₀ hz).mpr (le_of_not_ge h))]
      field_simp
      ring
  have he' : ((0 - 2*max (g-y*z) 0 * -y) * z - (g^2-(max (g-y*z) 0)^2)*1)/z^2 =
      -(min y (g/z))^2 := by rw [he, mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')]
  simpa only [layerRemainder, Function.comp_apply, Pi.sub_apply, Pi.div_apply, id_eq, he']
    using! hc

lemma layerRemainder_mono_cutoff {g l u z : ℝ} (hz : 0 < z) (hlu : l ≤ u) :
    layerRemainder g l z ≤ layerRemainder g u z := by
  unfold layerRemainder
  apply div_le_div_of_nonneg_right _ hz.le
  have h : max (g-u*z) 0 ≤ max (g-l*z) 0 :=
    max_le_max_right _ (sub_le_sub_left (mul_le_mul_of_nonneg_right hlu hz.le) _)
  exact sub_le_sub_left (pow_le_pow_left₀ (le_max_right _ _) h _) _

lemma layerRemainder_of_small {g y z : ℝ} (hz : 0 < z) (h : y*z ≤ g) :
    layerRemainder g y z = 2*g*y-y^2*z := by
  rw [layerRemainder, max_eq_left (sub_nonneg.mpr h)]
  field_simp
  ring

end
end SingularValueBounds.KL.GeneralUpper
