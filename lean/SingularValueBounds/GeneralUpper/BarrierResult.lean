import SingularValueBounds.GeneralUpper.Barrier

open MeasureTheory ProbabilityTheory

namespace SingularValueBounds.KL.GeneralUpper

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} [NeZero n]

/-- The general upper bound from the one-row MGF at the spectral levels. -/
theorem upper_tail_of_rows (hnm : n ≤ m) (X : Fin m → Ω → Fin n → ℝ)
    {K : ℝ} (hK : 1 ≤ K) (hind : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (hrow : ∀ i, RowEstimate μ (X i) K)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | Real.sqrt m + K*Real.sqrt n + 1.94*K*logParameter K +
      1.12*K*Real.sqrt (logParameter K)*t ≤ largestSingularValue (rowMatrix X ω)} ≤
      Real.exp (-t^2/2) := by
  apply upper_tail_of_barrier hnm X hK hind hX hrow _ ht
  intro b hb _
  exact ⟨by simpa only [Fintype.card_fin] using (upperBarrier (ι := Fin n) hK hb)⟩

end SingularValueBounds.KL.GeneralUpper
