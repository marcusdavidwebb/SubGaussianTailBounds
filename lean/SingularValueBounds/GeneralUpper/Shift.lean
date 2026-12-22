import SingularValueBounds.GeneralUpper.ShiftComparison
import SingularValueBounds.GeneralUpper.ShiftTail
import SingularValueBounds.GeneralUpper.RowScalar

open MeasureTheory
open scoped BigOperators Matrix

namespace SingularValueBounds.KL.GeneralUpper

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Construct all normalized comparison and refined-tail data from the original row hypotheses. -/
theorem shift_data {X : Ω → ι → ℝ} {K : ℝ}
    (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1 ≤ K)
    {R : Matrix ι ι ℝ} (hR : R.PosDef) {g b : ℝ} (hg : 0 < g)
    (hcap : K^2*Matrix.trace R+g*K^2*logParameter K*frobenius R ≤ b) (hb : b < 1) :
    ∃ Y q, ShiftData μ (upperNormalizedSpectrum R hR) Y
      (fun ω => ((1-b)*upperShift R hR (X ω))/K^2) (logParameter K) (1/K^2) g q := by
  let V := hR.isHermitian.eigenvectorUnitary
  let Y := normalizedRow V X K
  let q := shiftRate (R := R) K b
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hF : 0 < frobenius R := frobenius_pos hR
  have hq : 0 < q := div_pos (sub_pos.mpr hb) (mul_pos (sq_pos_of_pos hK0) hF)
  refine ⟨Y, q, ?_⟩
  exact {
    hx := fun i => div_pos (hR.eigenvalues_pos i) hF
    h2 := (upperNormalizedSpectrum_properties hR).2
    hL := one_le_logParameter hK
    hp := normalizedMean_eq_exp hK0
    hq := hq
    hg := hg
    hY := normalizedRow_measurable V hiso K
    hsg := normalizedRow_subgaussian V hK0 hsg
    hiso := normalizedRow_second V hiso
    hX := shiftVariable_measurable hR hiso.measurable K b
    hnn := shiftVariable_nonneg hR X hb
    hcomp := fun ω => normalizedRow_pointwise ω hR hK0 hb hcap
    htail := fun _ _ _ hz _ hxz hη ht ht1 htz _ hu =>
      normalized_shift_tail hK0 hiso.measurable hsg hR hcap hb hz hxz hη ht ht1 htz hu
    hsharp := fun _ _ _ _ hz hz1 hxz hη ha hm _ hνa _ hu =>
      normalized_shift_tail_sharp hK0 hiso.measurable hsg hR hcap hb hz hz1 hxz hη ha hm hνa hu
  }

end SingularValueBounds.KL.GeneralUpper
