import SingularValueBounds.Manuscript.Means
import SingularValueBounds.Manuscript.ScalarCenter

/-!
# Completion of §3 from the two comparisons and the Vₛ exponential bound

First use C₀ ≥ 24 to get scales 8K² and 96K², then use the weight estimate
at the common scale 96K². Finally apply Lemma 3.1 at twice that scale.
-/

open MeasureTheory Real

noncomputable section
namespace SubGaussian.Manuscript

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {K L C₀ F p t : ℝ} {U dm dp : Ω → ℝ} {V : ℝ → Ω → ℝ}

/-- One choice made before all distributional and matrix parameters. -/
def scalarThreshold : ℝ := max 24 (max (weightThreshold 96) (centeredThreshold (2 * 96)))

theorem scalarThreshold_ge : 24 ≤ scalarThreshold := le_max_left _ _

private theorem scalar_p_large (hK : 1 ≤ K) (hl : 1 ≤ L) (hC : 24 ≤ C₀)
    (hF : 0 < F) (hp : C₀ * K ^ 2 * L * F ≤ p) :
    0 ≤ p ∧ 1 ≤ 1 / (12 * K ^ 2 * F) * p / 2 := by
  have h : 24 * K ^ 2 * F ≤ p := by
    refine le_trans ?_ hp
    have hcl : 24 ≤ C₀ * L := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hcl (by positivity : 0 ≤ K ^ 2 * F)]
  refine ⟨(by positivity : 0 ≤ 24 * K ^ 2 * F).trans h, ?_⟩
  field_simp
  linarith

/-- Equation shift-norm-mean, with a single common scale coefficient. -/
theorem shift_norm_mean
    (hK : 1 ≤ K) (hL : L = log (exp 1 * K)) (hC : scalarThreshold ≤ C₀)
    (hF : 0 < F) (hp : C₀ * K ^ 2 * L * F ≤ p)
    (hU : PsiScale μ U (4 * K ^ 2)) (hm : (∫ ω, U ω ∂μ) = 1) (hu : ∀ ω, 0 ≤ U ω)
    (hdm : AEMeasurable dm μ) (hdp : AEMeasurable dp μ)
    (hnm : ∀ ω, 0 ≤ dm ω) (hnp : ∀ ω, 0 ≤ dp ω)
    (hminus : ∀ ω, U ω ≤ (1 + V 0 ω) * dm ω)
    (hplus : ∀ ω s, 0 ≤ s → s ≤ dp ω → (1 - V s ω) * dp ω ≤ U ω)
    (hv : ∀ s : ℝ, 0 ≤ s →
      Integrable (fun ω => exp ((1 / F + s / 2) * (V s ω - p) / (6 * K ^ 2))) μ ∧
      (∫ ω, exp ((1 / F + s / 2) * (V s ω - p) / (6 * K ^ 2)) ∂μ) ≤ exp ((3 - C₀ * L) / 6)) :
    PsiScale μ (Xminus p U dm) (96 * K ^ 2) ∧ PsiScale μ (Xplus p U dp) (96 * K ^ 2) ∧
      1 ≤ (∫ ω, Xminus p U dm ω ∂μ) ∧ (∫ ω, Xminus p U dm ω ∂μ) ≤ 2 ∧
      (∫ ω, Xplus p U dp ω ∂μ) ≤ 1 := by
  have hl := scalar_log_ge_one hK hL
  have h24 := scalarThreshold_ge.trans hC
  obtain ⟨hp0, hep⟩ := scalar_p_large hK hl h24 hF hp
  have hv1 : exp ((3 - C₀ * L) / 6) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hxm : PsiScale μ (Xminus p U dm) (96 * K ^ 2) :=
    (Xminus_scale hp0 hU hu hdm hnm).mono (by gcongr; norm_num)
  have hxp := Xplus_scale hK hF hU hdp hnp hplus fun s hs =>
    ⟨(hv s hs).1, (hv s hs).2.trans hv1⟩
  have hw := (le_max_left (weightThreshold 96) (centeredThreshold (2 * 96))).trans
    ((le_max_right 24 _).trans hC)
  obtain ⟨him, ham, hbm⟩ := weighted_V_mgf hK hL (by norm_num) hw hxm
    (Xminus_nonneg hp0 hu hnm) (hv 0 le_rfl)
  obtain ⟨hip, hap, hbp⟩ := weighted_V_mgf hK hL (by norm_num) hw hxp
    (Xplus_nonneg p U hnp) (hv 0 le_rfl)
  have hη : 0 < 1 / (12 * K ^ 2 * F) := by positivity
  obtain ⟨hlo, hhi⟩ := Xminus_mean hp0 hη hep hu hnm hminus hxm.integrable
    hU.integrable hm him (ham.trans hbm)
  exact ⟨hxm, hxp, hlo, hhi, Xplus_mean hη hep hnp
    (fun ω => hplus ω 0 le_rfl (hnp ω)) hxp.integrable hU.integrable hm hip (hap.trans hbp)⟩

/-- Lemma 2.1, scalar part. The deterministic and vector inputs are isolated
in the hypotheses, and t is the nonnegative MGF parameter. -/
theorem shiftMGF_of_scalar
    (hK : 1 ≤ K) (hL : L = log (exp 1 * K)) (hC : scalarThreshold ≤ C₀)
    (hF : 0 < F) (hp : C₀ * K ^ 2 * L * F ≤ p)
    (hU : PsiScale μ U (4 * K ^ 2)) (hm : (∫ ω, U ω ∂μ) = 1) (hu : ∀ ω, 0 ≤ U ω)
    (hdm : AEMeasurable dm μ) (hdp : AEMeasurable dp μ)
    (hnm : ∀ ω, 0 ≤ dm ω) (hnp : ∀ ω, 0 ≤ dp ω)
    (hminus : ∀ ω, U ω ≤ (1 + V 0 ω) * dm ω)
    (hplus : ∀ ω s, 0 ≤ s → s ≤ dp ω → (1 - V s ω) * dp ω ≤ U ω)
    (hv : ∀ s : ℝ, 0 ≤ s →
      Integrable (fun ω => exp ((1 / F + s / 2) * (V s ω - p) / (6 * K ^ 2))) μ ∧
      (∫ ω, exp ((1 / F + s / 2) * (V s ω - p) / (6 * K ^ 2)) ∂μ) ≤ exp ((3 - C₀ * L) / 6))
    (ht : 0 ≤ t) (ht' : t ≤ 1 / (C₀ * K ^ 2 * L)) :
    (Integrable (fun ω => exp (t * (1 - (1 + p) * dm ω))) μ ∧
      (∫ ω, exp (t * (1 - (1 + p) * dm ω)) ∂μ) ≤ exp (C₀ * K ^ 2 * L * t ^ 2)) ∧
    (Integrable (fun ω => exp (t * ((1 - p) * dp ω - 1))) μ ∧
      (∫ ω, exp (t * ((1 - p) * dp ω - 1)) ∂μ) ≤ exp (C₀ * K ^ 2 * L * t ^ 2)) := by
  obtain ⟨hxm, hxp, hlo, hhi, hup⟩ := shift_norm_mean hK hL hC hF hp hU hm hu
    hdm hdp hnm hnp hminus hplus hv
  have hp0 := (scalar_p_large hK (scalar_log_ge_one hK hL) (scalarThreshold_ge.trans hC) hF hp).1
  have hcc := (le_max_right (weightThreshold 96) (centeredThreshold (2 * 96))).trans
    ((le_max_right 24 _).trans hC)
  obtain ⟨h1, h2⟩ := reduced_shift_mgf hK hL (by norm_num) hcc hxm hxp
    (Xminus_nonneg hp0 hu hnm) (Xplus_nonneg p U hnp) hlo hhi hup ht ht'
  constructor
  · refine scalarExp_le ((aemeasurable_const.sub (hdm.const_mul _)).const_mul _) h1.1
      (fun ω => ?_) h1.2
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Xminus_le_shift hp0 U dm ω) 1) ht)
  · refine scalarExp_le (((hdp.const_mul _).sub aemeasurable_const).const_mul _) h2.1
      (fun ω => ?_) h2.2
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub (shift_le_Xplus p U hnp ω) le_rfl) ht)

end SubGaussian.Manuscript
