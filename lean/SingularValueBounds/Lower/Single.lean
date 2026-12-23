import SingularValueBounds.Lower.Transfer
import SingularValueBounds.Lower.Normalization

/-! # A single column: the exact lower shift has zero excess -/

namespace SingularValueBounds.KL

open MeasureTheory ProbabilityTheory Matrix Real

private theorem single_excess {Ω : Type*} {R : Matrix (Fin 1) (Fin 1) ℝ} (hR : R.PosDef)
    (X : Ω → Fin 1 → ℝ) (ω : Ω) : shiftExcess hR X ω = 0 := by
  have hp (i : Fin 1) : normalizedSpectrum hR i = 1 := by
    have he := normalizedSpectrum_sq hR
    rw [Fintype.sum_unique] at he
    rw [Subsingleton.elim i default]
    nlinarith only [he, normalizedSpectrum_pos hR default]
  have hP : compressionProjection (normalizedSpectrum hR) = 0 := by
    ext i j
    rw [Subsingleton.elim i j]
    simp [compressionProjection, vecMulVec_apply, hp]
  have hs : compressionMatrix (normalizedSpectrum hR) (normalizedSpectrum hR) =
      (1 : Matrix.unitaryGroup (Fin 1) ℝ).val * diagonal (fun _ => 0) *
        star (1 : Matrix.unitaryGroup (Fin 1) ℝ).val := by
    simp [compressionMatrix,hP]
  have he := normalized_lowerShift hR (X ω) (frobenius_pos hR).ne'
    (normalizedSpectrum_scale hR) (normalizedSpectrum_sq hR) hs (by simp)
  simp only [mul_zero, zero_div, zero_mul, Finset.sum_const_zero, add_zero] at he
  unfold shiftExcess quadraticForm
  rw [normalizedSpectrum_quadratic hR, he]
  by_cases h : lowerShift R hR (X ω) = 0
  · simp [h]
  · simp [div_self h]

theorem single_profile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℝ} (hK : 1 ≤ K) {m : ℕ} (X : Fin m → Ω → Fin 1 → ℝ)
    (d : ℝ) (hd : K*√(1:ℕ)+2.45*K*logParameter K < d) :
    ∃ k : LowerProfile (√(Fintype.card (Fin 1))),
      k.budget (K^2) 1 < d^2 ∧ ∀ i, k.controls μ (X i) K := by
  let k : LowerProfile (√(Fintype.card (Fin 1))) :=
    ⟨fun _ => 0, continuousOn_const, fun _ _ => le_rfl, by simp [AntitoneOn]⟩
  have hk := zero_lt_one.trans_le hK
  have hl := zero_lt_one.trans_le (one_le_logParameter hK)
  have hd' : 0 < d := lt_of_le_of_lt (by positivity) hd
  refine ⟨k, ?_, fun i R => ?_⟩
  · simpa [LowerProfile.budget, k] using sq_pos_of_pos hd'
  · rw [LowerProfile.cost_eq]
    simp only [single_excess, mul_zero, integral_zero, k, add_zero]
    exact mul_nonneg (sq_nonneg K) (trace_pos R.2).le

/-- The adjusted lower threshold in the one-column case. -/
theorem single_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {K : ℝ} (hnm : 1 ≤ m) (X : Fin m → Ω → Fin 1 → ℝ) (hK : 1 ≤ K)
    (hi : iIndepFun X μ) (hiso : ∀ i, CentredIsotropic μ (X i))
    (hsg : ∀ i, SubGaussianMGF μ (X i) K) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤
      √m - K*√(1:ℕ) - 2.45*K*logParameter K - 1.58*K*√(logParameter K)*t} ≤
      exp (-t^2/2) :=
  lower_tail_of_profiles hnm X hK hi hiso hsg (single_profile μ hK X) ht

end SingularValueBounds.KL
