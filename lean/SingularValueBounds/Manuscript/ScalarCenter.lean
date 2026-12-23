import SingularValueBounds.Manuscript.Scalar

/-!
# §3.1. Reduction to one-sided means and scales
-/

open MeasureTheory Real

noncomputable section
namespace SubGaussian.Manuscript

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {K L C C₀ t : ℝ} {X : Ω → ℝ}

/-- Centre at the actual expectation, and then move the centre to one in
the direction allowed by the sign of t. -/
theorem shift_center_mgf (hK : 1 ≤ K) (hL : L = log (exp 1 * K)) (hc : 0 < C)
    (hC : centeredThreshold (2 * C) ≤ C₀) (hx : PsiScale μ X (C * K ^ 2))
    (hn : ∀ ω, 0 ≤ X ω) (hm : (∫ ω, X ω ∂μ) ≤ 2)
    (hsign : t * ((∫ ω, X ω ∂μ) - 1) ≤ 0) (ht : |t| ≤ 1 / (C₀ * K ^ 2 * L)) :
    Integrable (fun ω => exp (t * (X ω - 1))) μ ∧
      (∫ ω, exp (t * (X ω - 1)) ∂μ) ≤ exp (C₀ * K ^ 2 * L * t ^ 2) := by
  let m := ∫ ω, X ω ∂μ
  let Y := fun ω => X ω - m
  have hi := hx.integrable
  have hj : PsiScale μ Y (2 * C * K ^ 2) := by rw [mul_assoc 2]; exact hx.center
  have hy : (∫ ω, Y ω ∂μ) = 0 := by
    unfold Y
    rw [integral_sub hi (integrable_const _)]
    simp [m]
  have ha : (∫ ω, |Y ω| ∂μ) ≤ 4 := by
    have hnn : 0 ≤ m := integral_nonneg hn
    have hl : ∀ ω, |Y ω| ≤ X ω + m := fun ω => by
      simpa only [abs_of_nonneg (hn ω), abs_of_nonneg hnn] using abs_sub (X ω) m
    refine (integral_mono hj.integrable.abs (hi.add (integrable_const _)) hl).trans ?_
    simp only [Pi.add_apply, integral_add hi (integrable_const _), integral_const, probReal_univ,
      one_smul]
    linarith
  obtain ⟨he, hu, _⟩ := centered_scalar_mgf hK hL (by positivity) hC hj hy ha ht
  refine scalarExp_le ((hx.meas.sub aemeasurable_const).const_mul _) he (fun ω => ?_) hu
  exact exp_le_exp.mpr (by unfold Y m; linarith)

/-- Equation shift-mgf-reduced. Use the centred estimate once at each sign. -/
theorem reduced_shift_mgf {Xm Xp : Ω → ℝ}
    (hK : 1 ≤ K) (hL : L = log (exp 1 * K)) (hc : 0 < C)
    (hC : centeredThreshold (2 * C) ≤ C₀)
    (hxm : PsiScale μ Xm (C * K ^ 2)) (hxp : PsiScale μ Xp (C * K ^ 2))
    (hnm : ∀ ω, 0 ≤ Xm ω) (hnp : ∀ ω, 0 ≤ Xp ω)
    (hlo : 1 ≤ ∫ ω, Xm ω ∂μ) (hhi : (∫ ω, Xm ω ∂μ) ≤ 2) (hup : (∫ ω, Xp ω ∂μ) ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / (C₀ * K ^ 2 * L)) :
    (Integrable (fun ω => exp (t * (1 - Xm ω))) μ ∧
      (∫ ω, exp (t * (1 - Xm ω)) ∂μ) ≤ exp (C₀ * K ^ 2 * L * t ^ 2)) ∧
    (Integrable (fun ω => exp (t * (Xp ω - 1))) μ ∧
      (∫ ω, exp (t * (Xp ω - 1)) ∂μ) ≤ exp (C₀ * K ^ 2 * L * t ^ 2)) := by
  constructor
  · have h := shift_center_mgf (t := -t) hK hL hc hC hxm hnm hhi
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hlo)) (by rwa [abs_neg, abs_of_nonneg ht])
    simpa only [neg_mul, ← mul_neg, neg_sub, neg_sq] using h
  · exact shift_center_mgf hK hL hc hC hxp hnp (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hup)) (by rwa [abs_of_nonneg ht])

end SubGaussian.Manuscript
