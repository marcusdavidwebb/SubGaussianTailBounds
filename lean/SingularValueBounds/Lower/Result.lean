import SingularValueBounds.Lower.Assembly
import SingularValueBounds.LowerTable.All

/-! # General lower singular-value tail -/
open MeasureTheory ProbabilityTheory Real
namespace SingularValueBounds.KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} [NeZero n]

theorem lower_tail_general (hnm : n ≤ m) (X : Fin m → Ω → Fin n → ℝ)
    {K : ℝ} (hK : 1 ≤ K) (hi : iIndepFun X μ)
    (hiso : ∀ i, CentredIsotropic μ (X i)) (hsg : ∀ i, SubGaussianMGF μ (X i) K)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤
      √m - K*√n - 2.45*K*logParameter K - 1.58*K*√(logParameter K)*t} ≤
      exp (-t^2/2) :=
  lower_tail_from_strips LowerTable.certified hnm X hK hi hiso hsg ht

end SingularValueBounds.KL
