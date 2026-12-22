import SingularValueBounds.GeneralUpper.Mean
import SingularValueBounds.GeneralUpper.Moments
import SingularValueBounds.GeneralUpper.RowAssembly

/-! The three moment estimates needed to assemble the upper row MGF. -/
open MeasureTheory
namespace SingularValueBounds.KL.GeneralUpper

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem row_moments {X : Ω → ι → ℝ} {K : ℝ}
    (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1 ≤ K)
    {R : Matrix ι ι ℝ} (hR : R.PosDef) {m g : ℝ} (hmg : Level m g)
    (hm : mass (upperNormalizedSpectrum R hR) ≤ m) {b : ℝ}
    (hcap : K^2*Matrix.trace R+g*K^2*logParameter K*frobenius R ≤ b) (hb : b<1) :
    let Z := fun ω => ((1-b)*upperShift R hR (X ω))/K^2
    let p := 1/K^2
    let B := 2*1.113^2*logParameter K
    (∫ ω, Z ω ∂μ) ≤ p ∧ (∫ ω, Z ω^2 ∂μ) ≤ p*(p+2*B) ∧
      (∀ j : ℕ, 3 ≤ j → j ≤ 15 → logParameter K ≤ 3 →
        (∫ ω, Z ω^j ∂μ) ≤ p*(j.factorial:ℝ)*B^(j-1)) := by
  obtain ⟨Y,q,D⟩ := shift_data hsg hiso hK hR (levelCoeff_pos hmg) hcap hb
  exact ⟨mean_of_shift D hmg hm, moments_of_shift D hmg hm⟩

end SingularValueBounds.KL.GeneralUpper
