import MainTheoremStatement
import SingularValueBounds.Canonical.Results
import SingularValueBounds.Optimality.Results

/-!
The six propositions checked by the `SingularValueBounds.CheckStatements` Lake
target. Their definitions and hypotheses are in `MainTheoremStatement.lean`;
the proof terms below are the two bounds and four independent obstructions.
The decimal literals are exact real numbers, and `u` allows any sample-space universe.

The admissible coefficients come from `Canonical/Constants.lean`. The negative
types below expand the companion statement against the actual root predicates.
-/

universe u

namespace SubGaussian.StatementChecks

theorem general : GeneralSingularValueTailBound.{u} 2.45 1.58 1.94 1.12 :=
  Current.general.{u}

theorem unit : UnitSingularValueTailBound.{u} 0.42 1.12 0.00 1.00 :=
  Current.unit.{u}

theorem unitLower : ∀ α β γ δ : ℝ, β ≤ 1.11 →
    ¬ UnitSingularValueTailBound.{u} α β γ δ :=
  Optimality.unitLower.{u}

theorem unitUpper : ∀ α β γ δ : ℝ, δ ≤ 0.99 →
    ¬ UnitSingularValueTailBound.{u} α β γ δ :=
  Optimality.unitUpper.{u}

theorem generalLower : ∀ α β γ δ : ℝ, β ≤ 1.57 →
    ¬ GeneralSingularValueTailBound.{u} α β γ δ :=
  Optimality.generalLower.{u}

theorem generalUpper : ∀ α β γ δ : ℝ, δ ≤ 1.11 →
    ¬ GeneralSingularValueTailBound.{u} α β γ δ :=
  Optimality.generalUpper.{u}

end SubGaussian.StatementChecks
