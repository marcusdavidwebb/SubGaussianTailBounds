import SingularValueBounds.GeneralUpper.RowAssembly
import SingularValueBounds.GeneralUpper.RowMoments

open MeasureTheory

namespace SingularValueBounds.KL.GeneralUpper

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The one-row upper MGF at any of the certified spectral levels. -/
theorem row {X : Ω → ι → ℝ} {K : ℝ}
    (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1 ≤ K)
    {R : Matrix ι ι ℝ} (hR : R.PosDef) {m g : ℝ} (hmg : Level m g)
    (hm : mass (upperNormalizedSpectrum R hR) ≤ m) {b t : ℝ}
    (hcap : K^2*Matrix.trace R+g*K^2*logParameter K*frobenius R ≤ b)
    (hb : b < 1) (ht : 0 ≤ t) (hvt : ((2*1.113^2:ℝ)*K^2*logParameter K)*t < 1) :
    Integrable (fun ω => Real.exp (t*((1-b)*upperShift R hR (X ω)))) μ ∧
    (∫ ω, Real.exp (t*((1-b)*upperShift R hR (X ω))) ∂μ) ≤
      Real.exp (t/(1-((2*1.113^2:ℝ)*K^2*logParameter K)*t)) := by
  have h := row_from_moments hsg hiso hK hR (levelCoeff_nonneg hmg) hcap hb
    (by simpa only [shiftVariable, slopeScale] using row_moments hsg hiso hK hR hmg hm hcap hb) ht
    (by simpa only [rowVariance] using hvt)
  simpa only [rowVariance] using h

theorem rowEstimate {X : Ω → ι → ℝ} {K : ℝ}
    (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1 ≤ K) :
    RowEstimate μ X K := by
  intro R hR m g hmg hm b hcap hb t ht hvt
  exact row hsg hiso hK hR hmg hm hcap hb ht hvt

end SingularValueBounds.KL.GeneralUpper
