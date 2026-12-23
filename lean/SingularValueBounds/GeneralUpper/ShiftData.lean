import SingularValueBounds.GeneralUpper.RowTail

open MeasureTheory
open scoped BigOperators Matrix

namespace SingularValueBounds.KL.GeneralUpper

/-- Row hypotheses and comparison bounds in the normalized eigenbasis of the resolvent. -/
structure ShiftData {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ι → ℝ) (Y : Ω → ι → ℝ) (X : Ω → ℝ) (L p g q : ℝ) : Prop where
  hx : ∀ i, 0 < x i
  h2 : ∑ i, (x i)^2 = 1
  hL : 1 ≤ L
  hp : p = Real.exp (2-2*L)
  hq : 0 < q
  hg : 0 < g
  hY : Measurable Y
  hsg : SubGaussianMGF μ Y 1
  hiso : ∀ u : ι → ℝ, u ⬝ᵥ u = 1 → (∫ ω, (u ⬝ᵥ Y ω)^2 ∂μ) = p
  hX : Measurable X
  hnn : ∀ ω, 0 ≤ X ω
  hcomp : ∀ ω, q*(X ω - ∑ i, (x i * Y ω i)^2) ≤
    X ω*((∑ i, normalizedUpperEigenvalue x i * (Y ω i)^2) - (∑ i, x i) - g*L)
  htail : ∀ z η t : ℝ, 0 < z → z ≤ 1 → (∀ i, (x i)^2 ≤ z) →
    (∑ i, (x i)^4) ≤ η → 0 < t → t ≤ 1/2 → 2*t*z < 1 →
    ∀ u : ℝ, 0 ≤ u → μ.real {ω | u < X ω} ≤
      Real.exp (t+η*(-Real.log (1-2*t*z)-2*t*z)/(2*z^2)) *
        Real.exp (-(t*(1+g*L/q)*u))
  hsharp : ∀ z η b ν : ℝ, 0 < z → z < 1 → (∀ i, (x i)^2 ≤ z) →
    (∑ i, (x i)^4) ≤ η → 0 < b → normalizedUpperMean x ≤ b → 0 ≤ ν →
    ν*b < 1 → ∀ u : ℝ, 0 ≤ u → μ.real {ω | u < X ω} ≤
      Real.exp (1/2+η*(-Real.log (1-z)-z)/(2*z^2)+
        (-Real.log (1-ν*b)-ν*b)/(2*b^2)) *
        Real.exp (-((1/2)*(1+(g*L+ν)/q)*u))

end SingularValueBounds.KL.GeneralUpper
