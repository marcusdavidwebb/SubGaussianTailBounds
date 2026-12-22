import SingularValueBounds.GeneralUpper.BarrierData
import SingularValueBounds.KL.Upper.ExactTails
import SingularValueBounds.Core.ScalarTail

open MeasureTheory

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Normalize by K² to apply the scalar exponential tail bounds. -/
def shiftVariable {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (X : Ω → ι → ℝ) (K b : ℝ) (ω : Ω) : ℝ :=
  ((1-b) * upperShift R hR (X ω)) / K^2

lemma shiftVariable_measurable {R : Matrix ι ι ℝ} (hR : R.PosDef) {X : Ω → ι → ℝ}
    (hX : Measurable X) (K b : ℝ) : Measurable (shiftVariable hR X K b) := by
  have hp : Measurable (fun ω => ((⟨R,hR⟩ : {R : Matrix ι ι ℝ // R.PosDef}), X ω)) :=
    measurable_const.prodMk hX
  have h := (measurable_upperShift (ι := ι)).comp hp
  exact (measurable_const.mul h).div_const _

omit [MeasurableSpace Ω] in
lemma shiftVariable_nonneg {R : Matrix ι ι ℝ} (hR : R.PosDef) (X : Ω → ι → ℝ)
    {K b : ℝ} (hb : b < 1) (ω : Ω) : 0 ≤ shiftVariable hR X K b ω :=
  div_nonneg (mul_nonneg (sub_pos.mpr hb).le (upperShift_nonneg hR _)) (sq_nonneg _)

theorem shiftVariable_tail {R : Matrix ι ι ℝ} (hR : R.PosDef) {X : Ω → ι → ℝ}
    {K b g : ℝ} (hK : 1 ≤ K) (hX : Measurable X) (hsg : SubGaussianMGF μ X K)
    (hg : 0 ≤ g) (hb : b < 1)
    (hcap : K^2*Matrix.trace R+g*K^2*logParameter K*frobenius R ≤ b)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u < shiftVariable hR X K b ω} ≤ 5*Real.exp (-(0.48*u)) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hK2 : 0 < K^2 := sq_pos_of_pos hK0
  have hL : 0 < logParameter K := zero_lt_one.trans_le (one_le_logParameter hK)
  have hF := frobenius_pos hR
  have ht : K^2*Matrix.trace R ≤ b := by
    linarith only [hcap, show 0 ≤ g*K^2*logParameter K*frobenius R by positivity]
  have h := upperShift_tail_family hsg hX hK0 hR ht hb
    (q := 0.96) (by norm_num) (by norm_num) (mul_nonneg hu hK2.le)
  have he : {ω | u < shiftVariable hR X K b ω} =
      {ω | u*K^2 < (1-b)*upperShift R hR (X ω)} := by
    ext ω
    exact lt_div_iff₀ hK2
  rw [he]
  apply h.trans_eq
  have hs : Real.sqrt (1 - 0.96) = 0.2 := by norm_num
  rw [hs]
  congr 1
  · norm_num
  · congr 1
    field_simp [hK2.ne']
    ring

end
end SingularValueBounds.KL.GeneralUpper
