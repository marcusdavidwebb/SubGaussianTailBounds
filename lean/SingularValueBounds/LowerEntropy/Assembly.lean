import SingularValueBounds.LowerEntropy.Expectation
import SingularValueBounds.LowerEntropy.Shift

/-! # Integrability and the mixed cost of the original shift -/

namespace SingularValueBounds.LowerEntropy

open MeasureTheory Matrix Real Finset KL SubGaussian.UnitLower

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ}
  {K L ρ R₃ W : ℝ} {R : Matrix ι ι ℝ} {β : ι → ℝ} {O : Matrix.unitaryGroup ι ℝ}

def e (μ : Measure Ω) (X : Ω → ι → ℝ) (K L : ℝ) (hR : R.PosDef) :=
  ((∫ ω, quadraticForm (lowerWeight R) X ω * shiftExcess hR X ω ∂μ) /
    (KL.frobenius R*K^2)-traceRatio ⟨R,hR⟩)/L

/-- The two sixth moments used by the residual estimate. -/
structure Sixth (μ : Measure Ω) (p : ι → ℝ) (X : Ω → ι → ℝ) (K L R₃ W : ℝ) : Prop where
  cubic : Integrable (fun ω => numerator p X ω ^ 3) μ ∧
    (∫ ω, numerator p X ω ^ 3 ∂μ) ≤ R₃*K^4*L^2
  mixed : Integrable (fun ω => numerator p X ω ^ 2*secondary p X ω) μ ∧
    (∫ ω, numerator p X ω ^ 2*secondary p X ω ∂μ) ≤ W*K^4*L^2

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [IsProbabilityMeasure μ] in
private lemma second_of_third {U : Ω → ℝ}
    (hk : 0 < K) (hl : 0 < L)
    (hU : Integrable U μ) (h₀ : ∀ ω, 0 ≤ U ω) (hmean : (∫ ω, U ω ∂μ) = 1)
    (h₂ : Integrable (fun ω => U ω^2) μ)
    (h₃ : Integrable (fun ω => U ω^3) μ)
    (h₃' : (∫ ω, U ω^3 ∂μ) ≤ R₃*K^4*L^2) :
    (∫ ω, U ω^2 ∂μ) ≤ √R₃*K^2*L := by
  let a := ∫ ω, U ω^2 ∂μ
  have hpt (ω : Ω) : 2*a*U ω^2 ≤ U ω^3 + a^2*U ω := by
    linarith only [mul_nonneg (h₀ ω) (sq_nonneg (U ω-a))]
  have hi := integral_mono (h₂.const_mul (2*a)) (h₃.add (hU.const_mul (a^2))) hpt
  rw [integral_const_mul, integral_add' h₃ (hU.const_mul _), integral_const_mul, hmean] at hi
  have hr : 0 ≤ R₃ := by
    have hv := (integral_nonneg fun ω => pow_nonneg (h₀ ω) 3).trans h₃'
    rw [mul_assoc] at hv
    exact nonneg_of_mul_nonneg_left hv (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt hr]
  unfold a at hi
  linarith only [hi,h₃']

lemma e_eq (hR : R.PosDef) (μ : Measure Ω) (X : Ω → ι → ℝ) (K L : ℝ) :
    e μ X K L hR =
      ((∫ ω, numerator (normalizedSpectrum hR) (rotated hR X) ω * excessRatio hR X K ω ∂μ)
        -(∑ i, normalizedSpectrum hR i))/L := by
  rw [numerator_eq, normalizedSpectrum_sum]
  simp only [excessRatio, ← mul_div_assoc, integral_div]
  rfl

omit [IsProbabilityMeasure μ] in
lemma numerator_mean (hR : R.PosDef) (hiso : CentredIsotropic μ X) :
    (∫ ω, numerator (normalizedSpectrum hR) (rotated hR X) ω ∂μ) = 1 := by
  rw [numerator_eq, hiso.quadratic_mean, lowerWeight_trace_one hR]

omit [Nonempty ι] [IsProbabilityMeasure μ] in
lemma numerator_mem (hR : R.PosDef) (hsg : SubGaussianMGF μ X K) :
    MemLp (numerator (normalizedSpectrum hR) (rotated hR X)) 2 μ := by
  rw [numerator_eq]
  exact hsg.quadratic_memLp_two _

omit [Nonempty ι] [IsProbabilityMeasure μ] in
lemma observable_mem (hsg : SubGaussianMGF μ X K) (p : ι → ℝ) (ν : ℝ) :
    MemLp (observable p X K ν) 2 μ := by
  unfold observable
  have h : MemLp (fun ω => GaussianPower.form
      (fun i => compressionMatrix p p i i + ν*p i^2) (X ω)) 2 μ := by
    rw [GaussianPower.form_eq_quad]
    exact hsg.quadratic_memLp_two _
  simpa only [div_eq_mul_inv] using h.mul_const (K^2)⁻¹

omit [IsProbabilityMeasure μ] in
lemma weighted_excess (hR : R.PosDef) (hsg : SubGaussianMGF μ X K)
    (hiso : CentredIsotropic μ X) :
    Integrable (fun ω => numerator (normalizedSpectrum hR) (rotated hR X) ω *
      excessRatio hR X K ω) μ := by
  rw [numerator_eq]
  simp only [excessRatio, ← mul_div_assoc]
  exact (shiftExcess_integrable hR hsg hiso).div_const _

theorem inputs (hR : R.PosDef) (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X)
    (hK : 0 < K) (hL : 0 < L) (hp : Compression (normalizedSpectrum hR) β O ρ)
    (h₆ : Sixth μ (normalizedSpectrum hR) (rotated hR X) K L R₃ W) :
    let p := normalizedSpectrum hR
    let Y := rotated hR X
    Inputs μ (numerator p Y) (observable p Y K 0) (secondary p Y) (excessRatio hR X K) K L ρ R₃ W := by
  intro p Y
  have hu := numerator_mem hR hsg
  have hm := numerator_mean hR hiso
  have h₁ := hu.integrable (by norm_num)
  have h₀ (ω) : 0 ≤ numerator p Y ω := sum_nonneg (fun _ _ => by positivity)
  have hS (ω) : 0 ≤ secondary p Y ω := sum_nonneg fun i _ =>
    mul_nonneg (((compressionMatrix_nonneg hp.pos p).pow 2).diag_nonneg) (sq_nonneg _)
  exact ⟨hK,hL,hp.b_nonneg,h₀,hS,hm,h₁,
    hu.integrable_mul (observable_mem (hsg.unitary hR.isHermitian.eigenvectorUnitary) p 0),
    weighted_excess hR hsg hiso, hu.integrable_sq,
    second_of_third hK hL h₁ h₀ hm hu.integrable_sq h₆.cubic.1 h₆.cubic.2,
    h₆.cubic.1,h₆.cubic.2,h₆.mixed.1,h₆.mixed.2,pointwise hR X hK hp⟩

end
end SingularValueBounds.LowerEntropy
