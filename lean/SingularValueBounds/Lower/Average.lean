import SingularValueBounds.Lower.Iteration
import SingularValueBounds.Lower.Gap

/-! # From row-dependent transforms to the lower singular-value event -/
open MeasureTheory ProbabilityTheory Finset
namespace SingularValueBounds.KL
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} [NeZero n]

/-- Use the tangent to the reciprocal at the deterministic average bound.
The individual denominators need not agree. -/
theorem sum_neg_div_le {D : ℕ → ℝ} {d ℓ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    (hD : ∀ i < m, 0 < D i) (hs : ∑ i ∈ range m, D i ≤ m * d) :
    ∑ i ∈ range m, -ℓ / D i ≤ -(m:ℝ) * ℓ / d := by
  calc
    _ ≤ ∑ i ∈ range m, ℓ / d^2 * (D i - 2*d) := by
      apply sum_le_sum
      intro i h
      have hi := hD i (mem_range.mp h)
      field_simp
      nlinarith only [mul_nonneg hℓ.le (sq_nonneg (D i - d))]
    _ = ℓ / d^2 * ((∑ i ∈ range m, D i) - m*(2*d)) := by
      rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    _ ≤ ℓ / d^2 * (m*d - m*(2*d)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hs _) (by positivity)
    _ = _ := by field_simp; ring

/-- A logarithmic one-row bound can depend on the step and on the
reachable state through the proof of that bound. -/
theorem LowerProfile.probability (k : LowerProfile (Real.sqrt (Fintype.card (Fin n))))
    (X : Fin m → Ω → Fin n → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    {a b u ℓ : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hu' : u = a*n/b) (hℓ : 0 < ℓ)
    (f : ℕ → ℝ)
    (hrow : ∀ (i : Fin m) (ω : Ω),
      let c := (k.barrier ha.le hb).rule
      let R := c.prepared (rowProcess c false (scalarResolvent u hu) X i.val ω).1
      Integrable (fun ξ => Real.exp (-ℓ * (1+b) * lowerShift R.val R.2 (X i ξ))) μ ∧
        (∫ ξ, Real.exp (-ℓ * (1+b) * lowerShift R.val R.2 (X i ξ)) ∂μ) ≤ Real.exp (f i.val))
    {x : ℝ} :
    μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤ x} ≤
      Real.exp (ℓ * ((1+b) * (x^2 + k.budget a n / b)) + ∑ i ∈ range m, f i) := by
  let c := (k.barrier ha.le hb).rule
  let S (ω : Ω) := (rowProcess c false (scalarResolvent u hu) X m ω).shifts
  have h := lower_compensated_iteration c (scalarResolvent u hu) X hX hi (-ℓ * (1+b)) f hrow
  have hθ : -ℓ * (1+b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hmk := measure_le_le_exp_mul_mgf (μ := μ) (X := S) (x^2 + k.budget a n / b) hθ h.1
  calc
    _ ≤ μ.real {ω | S ω ≤ x^2 + k.budget a n / b} := by
      refine measureReal_mono ?_
      intro ω hω
      change smallestSingularValue (rowMatrix X ω) ≤ x at hω
      change S ω ≤ _
      have hgap : S ω - k.budget a n / b ≤ smallestSingularValue (rowMatrix X ω)^2 :=
        k.lower_gap ha hb hu hu' X ω
      linarith only [hgap, pow_le_pow_left₀ (smallestSingularValue_nonneg _) hω 2]
    _ ≤ Real.exp (-(-ℓ * (1+b)) * (x^2 + k.budget a n / b)) *
        Real.exp (∑ i ∈ range m, f i) :=
      hmk.trans (mul_le_mul_of_nonneg_left h.2 (Real.exp_nonneg _))
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end SingularValueBounds.KL
