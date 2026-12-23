import MainTheoremStatement
import SingularValueBounds.Canonical.Results
import SingularValueBounds.Manuscript.Results

/-!
This file applies the two numerical proofs and the two formulations of the
independent resolvent theorem to literal propositions from the root statement.
The decimal literals are exact real numbers, and `u` allows any sample-space
universe.

The numerical coefficients come from `Canonical/Constants.lean`. The symbolic
statement uses the same universal witness in all four places.
-/

universe u

namespace SubGaussian.StatementChecks

theorem general : GeneralSingularValueTailBound.{u} 2.45 1.58 1.94 1.12 :=
  Current.general.{u}

theorem unit : UnitSingularValueTailBound.{u} 0.42 1.12 0.00 1.00 :=
  Current.unit.{u}

theorem symbolic : ∃ C₀ : ℝ, 0 < C₀ ∧
    SubGaussian.GeneralSingularValueTailBound.{u}
      C₀ (Real.sqrt (2 * C₀)) C₀ (Real.sqrt (C₀ / 2)) :=
  SubGaussian.Manuscript.symbolic.{u}

theorem main : ∃ α β γ δ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧
    SubGaussian.GeneralSingularValueTailBound.{u} α β γ δ :=
  SubGaussian.Manuscript.main.{u}

end SubGaussian.StatementChecks
