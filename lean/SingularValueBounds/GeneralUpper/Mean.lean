import SingularValueBounds.GeneralUpper.MeanSplit
import SingularValueBounds.GeneralUpper.Profile120
import SingularValueBounds.GeneralUpper.Profile160
import SingularValueBounds.GeneralUpper.Profile220
import SingularValueBounds.GeneralUpper.Profile250
import SingularValueBounds.GeneralUpper.Profile320
import SingularValueBounds.GeneralUpper.Profile380
import SingularValueBounds.GeneralUpper.Profile450
import SingularValueBounds.GeneralUpper.Profile510
import SingularValueBounds.GeneralUpper.Profile580
import SingularValueBounds.GeneralUpper.Profile650
import SingularValueBounds.GeneralUpper.Profile700
import SingularValueBounds.GeneralUpper.Profile750
import SingularValueBounds.GeneralUpper.Profile800
import SingularValueBounds.GeneralUpper.Profile850
import SingularValueBounds.GeneralUpper.Profile950
import SingularValueBounds.GeneralUpper.Profile1000

/-! Mean estimate for every correction level and every normalized shift. -/
open MeasureTheory
namespace SingularValueBounds.KL.GeneralUpper
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : ι → ℝ} {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p g q : ℝ}

set_option maxHeartbeats 2000000 in
theorem mean_of_shift (D : ShiftData μ x Y X L p g q)
    {m : ℝ} (hmg : Level m g) (hm : mass x ≤ m) : (∫ ω, X ω ∂μ) ≤ p := by
  rcases hmg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact mean_profile checked120 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked160 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked220 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked250 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked320 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked380 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked450 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked510 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked580 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked650 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked700 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked750 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked800 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked850 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked950 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)
  · exact mean_profile checked1000 D (by norm_num) (by norm_num at hm ⊢; exact hm) (by norm_num)

end SingularValueBounds.KL.GeneralUpper
