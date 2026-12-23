import SingularValueBounds.GeneralUpper.BarrierResult
import SingularValueBounds.GeneralUpper.Row

open MeasureTheory ProbabilityTheory

namespace SingularValueBounds.KL

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} [NeZero n]

/-- The inclusive general upper singular-value bound at intercept 1.94 and slope 1.12. -/
theorem upper_tail_general (hnm : n ≤ m) (X : Fin m → Ω → Fin n → ℝ)
    {K : ℝ} (hK : 1 ≤ K) (hind : iIndepFun X μ)
    (hiso : ∀ i, CentredIsotropic μ (X i)) (hsg : ∀ i, SubGaussianMGF μ (X i) K)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | Real.sqrt m + K*Real.sqrt n + 1.94*K*logParameter K +
      1.12*K*Real.sqrt (logParameter K)*t ≤ largestSingularValue (rowMatrix X ω)} ≤
      Real.exp (-t^2/2) :=
  GeneralUpper.upper_tail_of_rows hnm X hK hind (fun i => (hiso i).measurable)
    (fun i => GeneralUpper.rowEstimate (hsg i) (hiso i) hK) ht

end SingularValueBounds.KL
