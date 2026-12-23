import MainTheoremStatement
import SingularValueBounds.Canonical.Results
import SingularValueBounds.Manuscript.Results
import SingularValueBounds.Optimality.Results

/-!
The eight exact targets use the predicates of the root statement. They cover
the two numerical bounds, the symbolic and existential formulations of the
resolvent proof, and the four independent obstructions. The decimal literals
are exact real numbers. The universe `u` is arbitrary.

The numeric coefficients come from `Canonical/Constants.lean`. The symbolic
statement uses the same universal witness in all four places. The negative
types below expand the companion statement against the actual root predicates.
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
