import SingularValueBounds.KL.Lower.RowEstimates

/-!
# Laplace estimate for the exact lower shift

Clipping the excess at zero permits a nonquadratic cost estimate. The
quadratic comparison is used only to prove integrability. The bound on
the mixed moment may use the finer compressed resolvent.
-/

open MeasureTheory
open scoped Matrix
namespace SingularValueBounds.KL
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {K : ℝ}
  {R : Matrix ι ι ℝ}

/-- Zero on a zero shift, as division by zero in ℝ is total. -/
def shiftExcess (hR : R.PosDef) (X : Ω → ι → ℝ) (ω : Ω) : ℝ :=
  max 0 (quadraticForm (lowerWeight R) X ω / lowerShift R hR (X ω) - 1)

omit [MeasurableSpace Ω] in
theorem shiftExcess_bounds (hR : R.PosDef) (X : Ω → ι → ℝ) (ω : Ω) :
    0 ≤ shiftExcess hR X ω ∧
    shiftExcess hR X ω ≤ quadraticForm (lowerComparison0 R hR) X ω ∧
    quadraticForm (lowerWeight R) X ω ≤
      (1 + shiftExcess hR X ω) * lowerShift R hR (X ω) := by
  have h := lowerShift_comparison0 hR (X ω)
  change quadraticForm (lowerWeight R) X ω ≤
    (1 + quadraticForm (lowerComparison0 R hR) X ω) * lowerShift R hR (X ω) at h
  have hB := quadraticForm_nonneg (lowerComparison0_posDef hR).posSemidef X ω
  unfold shiftExcess
  refine ⟨le_max_left _ _, ?_⟩
  rcases (lowerShift_nonneg hR (X ω)).eq_or_lt with hzero | hpos
  · rw [← hzero] at h ⊢
    simp only [mul_zero, div_zero, zero_sub, max_eq_left (neg_nonpos.mpr zero_le_one)] at h ⊢
    exact ⟨hB, h⟩
  · refine ⟨max_le hB ?_, (div_le_iff₀ hpos).mp ?_⟩
    · linarith only [(div_le_iff₀ hpos).mpr h]
    · exact sub_le_iff_le_add'.mp (le_max_right _ _)

omit [IsProbabilityMeasure μ] in
set_option maxHeartbeats 900000 in
theorem shiftExcess_measurable (hR : R.PosDef) (hsg : SubGaussianMGF μ X K)
    (hiso : CentredIsotropic μ X) :
    AEMeasurable (shiftExcess hR X) μ ∧
    AEMeasurable (fun ω => lowerShift R hR (X ω)) μ := by
  have hpair : Measurable (fun ω => ((⟨R,hR⟩ : {Q : Matrix ι ι ℝ // Q.PosDef}), X ω)) :=
    measurable_const.prodMk hiso.measurable
  have hm0 := (measurable_lowerShift (ι := ι)).comp hpair
  have hm : Measurable (fun ω => lowerShift R hR (X ω)) := hm0
  have ht := (hsg.quadratic_memLp_two (lowerWeight R)).aestronglyMeasurable.aemeasurable
  exact ⟨aemeasurable_const.max ((ht.div hm.aemeasurable).sub aemeasurable_const),
    hm.aemeasurable⟩

omit [IsProbabilityMeasure μ] in
theorem shiftExcess_integrable (hR : R.PosDef) (hsg : SubGaussianMGF μ X K)
    (hiso : CentredIsotropic μ X) :
    Integrable (fun ω => quadraticForm (lowerWeight R) X ω * shiftExcess hR X ω) μ := by
  have ht := hsg.quadratic_memLp_two (lowerWeight R)
  have hq := (shiftExcess_measurable hR hsg hiso).1
  apply (ht.integrable_mul (hsg.quadratic_memLp_two (lowerComparison0 R hR))).mono'
    ((ht.aestronglyMeasurable.aemeasurable.mul hq).aestronglyMeasurable)
  filter_upwards [] with ω
  have ht0 := quadraticForm_nonneg (lowerWeight_posSemidef hR) X ω
  obtain ⟨h0, hbound, _⟩ := shiftExcess_bounds hR X ω
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 h0)]
  exact mul_le_mul_of_nonneg_left hbound ht0

theorem shiftExcess_laplace (hR : R.PosDef) (hsg : SubGaussianMGF μ X K)
    (hiso : CentredIsotropic μ X) (hK : 1 ≤ K) {b ℓ : ℝ}
    (hcost : (∫ ω, quadraticForm (lowerWeight R) X ω * shiftExcess hR X ω ∂μ) ≤ b)
    (hℓ : 0 ≤ ℓ) :
    Integrable (fun ω => Real.exp (-ℓ * (1+b) * lowerShift R hR (X ω))) μ ∧
      (∫ ω, Real.exp (-ℓ * (1+b) * lowerShift R hR (X ω)) ∂μ) ≤
        Real.exp (-ℓ / (1 + (499/100 * K^2 * logParameter K) * ℓ)) := by
  have ht := hsg.quadratic_memLp_two (lowerWeight R)
  obtain ⟨hq, hd⟩ := shiftExcess_measurable hR hsg hiso
  have hp := lowerWeight_posSemidef hR
  have htr := lowerWeight_trace_one hR
  have h := lower_laplace (ht.integrable (by norm_num)) ht.integrable_sq
    (shiftExcess_integrable hR hsg hiso) hq hd
    (quadraticForm_nonneg hp X) (fun ω => (shiftExcess_bounds hR X ω).1)
    (fun ω => lowerShift_nonneg hR (X ω)) ((hiso.quadratic_mean _).trans htr)
    (quadratic_second_lower_offset hsg hiso hK _ hp htr) hcost
    (fun ω => (shiftExcess_bounds hR X ω).2.2) hℓ
  simpa only [add_sub_cancel_right] using h

end
end SingularValueBounds.KL
