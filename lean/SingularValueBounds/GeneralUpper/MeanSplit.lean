import SingularValueBounds.GeneralUpper.MeanCover
import SingularValueBounds.GeneralUpper.ProfileLarge

/-! Applying the last spectral ranges, with a separate large-coordinate case. -/
open MeasureTheory Real Set
namespace SingularValueBounds.KL.GeneralUpper
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : ι → ℝ} {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p g q : ℝ}

theorem mean_large (D : ShiftData μ x Y X L p g q) (hg : 2.06 ≤ g)
    (ht : 0.71 < spectralTop x) : (∫ ω, X ω ∂μ) ≤ p := by
  have h₀ : (⟨71,100⟩:Fr).val < spectralTop x := by norm_num; linarith
  have h₁ := (spectralTop_bounds (fun i => (D.hx i).le) D.h2).2
  rcases intervalsCover_sound Large.ranges_cover h₀.le (by simpa using h₁) with he | ⟨r,hr,hx⟩
  · exact (h₀.ne he.symm).elim
  have hall := List.all_eq_true.mp Large.ranges_checked
  apply Large.Range.sound (hall r hr) D hg hx
  simpa using checkPass_sound Large.point_checked

theorem mean_profile {m c top : Fr} {ss : List Strip}
    (h : checkProfile m c top ss = true)
    (D : ShiftData μ x Y X L p g q) (hc : c.val = g) (hm : mass x ≤ m.val)
    (ht : top.val = 1 ∨ (top.val = 0.71 ∧ 2.06 ≤ g)) :
    (∫ ω, X ω ∂μ) ≤ p := by
  subst g
  rcases ht with htop | ⟨htop,hg⟩
  · exact profile_sound h D hm (htop.symm ▸ (spectralTop_bounds (fun i => (D.hx i).le) D.h2).2)
  rcases le_or_gt (spectralTop x) 0.71 with hx|hx
  · exact profile_sound h D hm (by rwa [htop])
  exact mean_large D hg hx

end SingularValueBounds.KL.GeneralUpper
