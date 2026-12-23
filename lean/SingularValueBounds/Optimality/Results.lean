import SingularValueBounds.Optimality.Lower
import SingularValueBounds.Optimality.UnitUpper
import SingularValueBounds.Optimality.Upper
import SingularValueBounds.Canonical.Results

/-! The preceding hundredth fails in each case. The positive results are
needed only here, to show that the four minima are attained. -/
namespace SubGaussian.Optimality
universe u

theorem unitLowerGrid : IsLeast (lowerIndices UnitSingularValueTailBound.{u}) 112 := by
  constructor
  · refine ⟨0.42, 0.00, 1.00, ?_⟩
    rw [show ((112 : ℕ) : ℝ) / 100 = 1.12 by norm_num]
    exact Current.unit.{u}
  · rintro j ⟨α, γ, δ, h⟩
    by_contra! hj
    refine unitLower.{u} α _ γ δ ?_ h
    have hle : (j : ℝ) ≤ 111 := by exact_mod_cast (show j ≤ 111 by omega)
    linarith

theorem unitUpperGrid : IsLeast (upperIndices UnitSingularValueTailBound.{u}) 100 := by
  constructor
  · refine ⟨0.42, 1.12, 0.00, ?_⟩
    rw [show ((100 : ℕ) : ℝ) / 100 = 1.00 by norm_num]
    exact Current.unit.{u}
  · rintro k ⟨α, β, γ, h⟩
    by_contra! hk
    refine unitUpper.{u} α β γ _ ?_ h
    have hle : (k : ℝ) ≤ 99 := by exact_mod_cast (show k ≤ 99 by omega)
    linarith

theorem generalLowerGrid : IsLeast (lowerIndices GeneralSingularValueTailBound.{u}) 158 := by
  constructor
  · refine ⟨2.45, 1.94, 1.12, ?_⟩
    rw [show ((158 : ℕ) : ℝ) / 100 = 1.58 by norm_num]
    exact Current.general.{u}
  · rintro j ⟨α, γ, δ, h⟩
    by_contra! hj
    refine generalLower.{u} α _ γ δ ?_ h
    have hle : (j : ℝ) ≤ 157 := by exact_mod_cast (show j ≤ 157 by omega)
    linarith

theorem generalUpperGrid : IsLeast (upperIndices GeneralSingularValueTailBound.{u}) 112 := by
  constructor
  · refine ⟨2.45, 1.58, 1.94, ?_⟩
    rw [show ((112 : ℕ) : ℝ) / 100 = 1.12 by norm_num]
    exact Current.general.{u}
  · rintro k ⟨α, β, γ, h⟩
    by_contra! hk
    refine generalUpper.{u} α β γ _ ?_ h
    have hle : (k : ℝ) ≤ 111 := by exact_mod_cast (show k ≤ 111 by omega)
    linarith

end SubGaussian.Optimality
