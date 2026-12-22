import SingularValueBounds.Canonical.StatementEquivalence
import SingularValueBounds.GeneralUpper.Result
import SingularValueBounds.Lower.Result

/-! # The general quartet at arbitrary sample-space universe -/
namespace SingularValueBounds.Canonical
open SubGaussian
universe u

theorem general_improved :
    SubGaussian.GeneralSingularValueTailBound.{u} 2.45 1.58 1.94 1.12 := by
  intro K hK
  apply SubGaussian.tailBoundAt_of_measurable
  intro Ω _ μ _ m n A hn hnm hm hi hiso hsg t ht
  let : NeZero n := ⟨by omega⟩
  let X := fun i ω => A ω i
  have hr (i : Fin m) : CentredIsotropic μ (X i) := by
    have h := previousIsCentredIsotropic_of_nla (K := K) (hm i) (hsg i) (hiso i)
    exact centredIsotropic_of_coordinates (hm i) h.centred h.isotropic
  have hs (i : Fin m) : SubGaussianMGF μ (X i) K :=
    subGaussianMGF_of_directions (isSubgaussianVector_iff_previous.mp (hsg i))
  have hl (ω : Ω) : SingularValueBounds.smallestSingularValue (rowMatrix X ω) =
      NLAlib.singularValues (A ω) (n-1) :=
    (smallestSingularValue_eq hn (A ω)).symm.trans (Previous.smallestSingularValue_eq_nla hn _)
  have hu (ω : Ω) : SingularValueBounds.largestSingularValue (rowMatrix X ω) =
      NLAlib.singularValues (A ω) 0 :=
    (largestSingularValue_eq hn (A ω)).symm.trans (Previous.largestSingularValue_eq_nla hn _)
  constructor
  · simpa only [hl, logParameter_eq hK] using!
      KL.lower_tail_general hnm X hK hi hr hs ht
  · simpa only [hu, logParameter_eq hK, ge_iff_le] using!
      KL.upper_tail_general hnm X hK hi hr hs ht

end SingularValueBounds.Canonical
