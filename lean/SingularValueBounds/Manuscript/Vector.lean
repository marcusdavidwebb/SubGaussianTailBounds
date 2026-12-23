import MainTheoremStatement
import Mathlib

/-! # Unit directions and the variance proxy

Here the MGF convention uses a witness at the endpoint itself. -/

open MeasureTheory ProbabilityTheory NLAlib
open scoped NNReal

namespace SubGaussian.Manuscript

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Fin n → ℝ} {c : ℝ≥0}

/-- Normalise the projection direction before applying the scalar MGF bound.
The converse recovers the exact unit-direction bound from the all-direction proxy. -/
theorem unit_projection_iff :
    IsSubgaussianVector a c μ ↔
      ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 u‖ = 1 →
        HasSubgaussianMGF (fun ω => u ⬝ᵥ a ω) c μ := by
  constructor
  · intro ha u hu
    have hu' : ‖WithLp.toLp 2 u‖₊ = 1 := NNReal.eq hu
    simpa only [RCLike.re_to_real, hu', one_pow, mul_one] using ha.hasSubgaussianMGF u
  · intro h
    refine ⟨fun u => ?_⟩
    simp only [RCLike.re_to_real]
    by_cases hu : u = 0
    · simp [hu]
    let r := ‖WithLp.toLp 2 u‖
    have hr : 0 < r := norm_pos_iff.mpr (by simpa using hu)
    have hn : ‖WithLp.toLp 2 (r⁻¹ • u)‖ = 1 := by
      change ‖r⁻¹ • WithLp.toLp 2 u‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ hr.ne'
    have hp := (h _ hn).const_mul r
    have heq (ω : Ω) : r * ((r⁻¹ • u) ⬝ᵥ a ω) = u ⬝ᵥ a ω := by
      rw [smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
    simp only [heq] at hp
    rw [mul_comm c]
    exact hp

/-- Measurability, integrability and centring follow under the probability
assumption, including when only the unit directions were given. -/
theorem projection_moments
    (h : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 u‖ = 1 →
      HasSubgaussianMGF (fun ω => u ⬝ᵥ a ω) c μ) :
    AEMeasurable a μ ∧ ∀ u : Fin n → ℝ,
      Integrable (fun ω => u ⬝ᵥ a ω) μ ∧ (∫ ω, u ⬝ᵥ a ω ∂μ) = 0 := by
  have ha := unit_projection_iff.mpr h
  refine ⟨ha.aemeasurable, fun u => ?_⟩
  have hp := ha.hasSubgaussianMGF u
  simp only [RCLike.re_to_real] at hp
  exact ⟨memLp_one_iff_integrable.mp (by simpa using hp.memLp 1), hp.integral_eq_zero⟩

end SubGaussian.Manuscript
