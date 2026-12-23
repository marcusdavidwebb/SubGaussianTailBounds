import MainTheoremStatement

/-! Optimality on the grid of hundredths. Only the indicated slope is
constrained. In particular, a correction may be any fixed real number. -/
namespace SubGaussian.Optimality
universe u

def UnitLowerObstruction : Prop :=
  ∀ α β γ δ : ℝ, β ≤ 1.11 → ¬ UnitSingularValueTailBound.{u} α β γ δ

def UnitUpperObstruction : Prop :=
  ∀ α β γ δ : ℝ, δ ≤ 0.99 → ¬ UnitSingularValueTailBound.{u} α β γ δ

def GeneralLowerObstruction : Prop :=
  ∀ α β γ δ : ℝ, β ≤ 1.57 → ¬ GeneralSingularValueTailBound.{u} α β γ δ

def GeneralUpperObstruction : Prop :=
  ∀ α β γ δ : ℝ, δ ≤ 1.11 → ¬ GeneralSingularValueTailBound.{u} α β γ δ

/-- Grid indices for which some choice of the remaining coefficients works. -/
def lowerIndices (bound : ℝ → ℝ → ℝ → ℝ → Prop) : Set ℕ :=
  {j | ∃ α γ δ : ℝ, bound α ((j : ℝ) / 100) γ δ}

def upperIndices (bound : ℝ → ℝ → ℝ → ℝ → Prop) : Set ℕ :=
  {k | ∃ α β γ : ℝ, bound α β γ ((k : ℝ) / 100)}

end SubGaussian.Optimality
