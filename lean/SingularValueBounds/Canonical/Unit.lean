import SingularValueBounds.Canonical.StatementEquivalence
import SingularValueBounds.UnitLower.Result
import SingularValueBounds.UnitUpper.UpperTails

/-! # Unit singular-value tails with zero upper intercept -/
namespace SingularValueBounds.Canonical
universe u

/-- The measurable version of the original statement accepts a zero
intercept. Both one-sided events include their thresholds. -/
theorem unit_improved :
    SubGaussian.UnitSingularValueTailBound.{u} 0.42 1.12 0.00 1.00 := by
  apply SubGaussian.tailBoundAt_of_measurable
  intro Ω _ μ _ m n A hn hnm hm hi hiso hsg t ht
  have hA : Measurable A := measurable_pi_lambda _ hm
  have hs : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ := by
    simpa using! hsg
  constructor
  · simpa using!
      SubGaussian.UnitLower.lower μ m n A hn hnm hA hi hiso hs t ht
  · norm_num
    simpa using SubGaussian.sharp_unit_upper μ m n A hn hnm hi hiso hsg t ht

end SingularValueBounds.Canonical
