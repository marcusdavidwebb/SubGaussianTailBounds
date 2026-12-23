import MainTheoremStatement
import Mathlib.Probability.Distributions.Gaussian.Real
import SingularValueBounds.Optimality.Column
import SingularValueBounds.Optimality.Statement

/-! A single standard Gaussian entry rules out any unit upper slope below one. -/

open MeasureTheory ProbabilityTheory Real

namespace SubGaussian.Optimality

universe u

/-- On the interval from `t - 2` to `t - 1` the Gaussian density is at least its
right endpoint value. Even this one-sided contribution beats the proposed tail. -/
private lemma gaussian_interval {t : ℝ} (ht : 2 + √(2 * π) ≤ t) :
    exp (-(t ^ 2) / 2) < (gaussianReal 0 1 (Set.Icc (t - 2) (t - 1))).toReal := by
  have hs : 0 < √(2 * π) := by positivity
  have he : √(2 * π) < exp (t - 1 / 2) := by linarith [add_one_le_exp (t - 1 / 2)]
  have hd : exp (-(t ^ 2) / 2) < gaussianPDFReal 0 1 (t - 1) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [lt_inv_mul_iff₀ hs, show -((t - 1) ^ 2) / 2 = t - 1 / 2 + -(t ^ 2) / 2 by ring,
      Real.exp_add]
    exact mul_lt_mul_of_pos_right he (exp_pos _)
  have hmono : ∀ x ∈ Set.Icc (t - 2) (t - 1),
      gaussianPDFReal 0 1 (t - 1) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hs.le)
    apply Real.exp_le_exp.mpr
    have hsq := pow_le_pow_left₀ (by linarith [hx.1] : 0 ≤ x) hx.2 2
    linarith
  have hi := setIntegral_ge_of_const_le_real measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hmono
    (integrable_gaussianPDFReal 0 1).integrableOn
  rw [Real.volume_real_Icc_of_le (by linarith), show t - 1 - (t - 2) = 1 by ring,
    mul_one] at hi
  rw [gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
    ((exp_pos _).le.trans (hd.le.trans hi))]
  exact hd.trans_le hi

/-- At unit proxy, a fixed additive shift cannot compensate for a slope below one. -/
theorem unitUpper_lt_one (α β γ δ : ℝ) (hδ : δ < 1) :
    ¬ UnitSingularValueTailBound.{u} α β γ δ := by
  intro h
  let X : ULift.{u} ℝ ≃ᵐ ℝ := MeasurableEquiv.ulift
  let μ := (gaussianReal 0 1).map X.symm
  have hX : HasLaw X (gaussianReal 0 1) μ := by
    refine ⟨X.measurable.aemeasurable, ?_⟩
    dsimp only [μ]
    rw [Measure.map_map X.measurable X.symm.measurable]
    simp
  let : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hmgf : HasSubgaussianMGF X ⟨(1 : ℝ) ^ 2, sq_nonneg _⟩ μ := by
    constructor
    · intro t
      rw [← mgf_pos_iff, mgf_gaussianReal hX.map_eq]
      exact exp_pos _
    · intro t
      change mgf X μ t ≤ exp ((1 : ℝ) ^ 2 * t ^ 2 / 2)
      simp [mgf_gaussianReal hX.map_eq]
  have hsq : (∫ ω, X ω ^ 2 ∂μ) = 1 := by
    have hv := hX.variance_eq
    rw [variance_eq_integral hX.aemeasurable, hX.integral_eq] at hv
    simpa using hv
  let A : ULift.{u} ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun ω _ _ => X ω
  let t := max (2 + √(2 * π)) ((4 + γ) / (1 - δ))
  have ht : 2 + √(2 * π) ≤ t := le_max_left _ _
  have ht' := (div_le_iff₀ (sub_pos.mpr hδ)).mp
    (show (4 + γ) / (1 - δ) ≤ t from le_max_right _ _)
  have hub := (h μ 1 1 A le_rfl le_rfl iIndepFun.of_subsingleton
    (fun _ => column_isotropic hmgf hsq) (fun _ => column_subgaussian hmgf) t
    (le_trans (by positivity) ht)).2
  simp only [Nat.cast_one, Real.sqrt_one, mul_one, Real.log_exp] at hub
  apply (gaussian_interval ht).not_ge
  refine le_trans ?_ hub
  rw [← hX.map_eq, Measure.map_apply X.measurable measurableSet_Icc]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro ω hω
  have hl : t - 2 ≤ X ω := hω.1
  change 1 + 1 + γ + δ * t ≤ NLAlib.singularValues (A ω) 0
  rw [singularValues_column]
  simp only [Fin.sum_univ_one, A, Real.sqrt_sq_eq_abs]
  exact le_trans (by linarith) (le_abs_self _)

/-- The preceding hundredth fails for the unit upper tail. -/
theorem unitUpper : UnitUpperObstruction.{u} := by
  intro α β γ δ hδ
  exact unitUpper_lt_one α β γ δ (by linarith)

end SubGaussian.Optimality
