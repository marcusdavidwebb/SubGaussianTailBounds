import SingularValueBounds.KL.Upper.ComparisonNormMatrices

namespace SingularValueBounds.KL.GeneralUpper

/-- Spectral mass measuring the departure from small normalised eigenvalues. -/
noncomputable def mass {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, (x i)^2 * (1 - (max (1 - 4*x i) 0)^2)

/-- The pairs of spectral mass caps and row coefficients in the row estimates. -/
def Level (m g : ℝ) : Prop :=
  (m=0.12 ∧ g=1.67) ∨ (m=0.16 ∧ g=1.69) ∨ (m=0.22 ∧ g=1.71) ∨
  (m=0.25 ∧ g=1.72) ∨ (m=0.32 ∧ g=1.75) ∨ (m=0.38 ∧ g=1.78) ∨
  (m=0.45 ∧ g=1.81) ∨ (m=0.51 ∧ g=1.83) ∨ (m=0.58 ∧ g=1.86) ∨
  (m=0.65 ∧ g=1.90) ∨ (m=0.70 ∧ g=1.93) ∨ (m=0.75 ∧ g=1.95) ∨
  (m=0.80 ∧ g=1.98) ∨ (m=0.85 ∧ g=2.035) ∨ (m=0.95 ∧ g=2.06) ∨
  (m=1 ∧ g=2.09)

end SingularValueBounds.KL.GeneralUpper
