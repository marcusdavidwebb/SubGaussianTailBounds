import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

/-! The two published quartets, as exact rationals. Documentation and the
verification specification read these values; numerical proof witnesses may use
other exact internal constants. -/
namespace SubGaussian.Constants

noncomputable abbrev generalAlpha : ℝ := 2.45
noncomputable abbrev generalBeta : ℝ := 1.58
noncomputable abbrev generalGamma : ℝ := 1.94
noncomputable abbrev generalDelta : ℝ := 1.12

noncomputable abbrev unitAlpha : ℝ := 0.42
noncomputable abbrev unitBeta : ℝ := 1.12
noncomputable abbrev unitGamma : ℝ := 0.00
noncomputable abbrev unitDelta : ℝ := 1.00

/-- All published coefficients are nonnegative, including the zero unit intercept. -/
theorem nonnegative :
    0 ≤ generalAlpha ∧ 0 ≤ generalBeta ∧ 0 ≤ generalGamma ∧ 0 ≤ generalDelta ∧
    0 ≤ unitAlpha ∧ 0 ≤ unitBeta ∧ 0 ≤ unitGamma ∧ 0 ≤ unitDelta := by
  norm_num [generalAlpha, generalBeta, generalGamma, generalDelta,
    unitAlpha, unitBeta, unitGamma, unitDelta]

end SubGaussian.Constants
