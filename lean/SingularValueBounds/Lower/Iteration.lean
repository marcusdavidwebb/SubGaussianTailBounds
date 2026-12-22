import SingularValueBounds.Lower.Reachable
import SingularValueBounds.KL.Transfer

/-! # Varying the one-row transform with the rank of the past Gram matrix

At step i only states obtained after i rows need the one-row estimate.
Taking the image of the measurable state as its codomain retains this
information without a measurability condition on the rank or the eigenbasis.
-/
open MeasureTheory ProbabilityTheory Set
namespace SingularValueBounds.KL
noncomputable section
set_option maxHeartbeats 1200000
attribute [local irreducible] CorrectionRule.prepared exactShift rowGap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} [NeZero n]

/-- Iteration with a different logarithmic upper bound at each step. -/
theorem lower_compensated_iteration (c : CorrectionRule (Fin n)) (R₀ : PositiveResolvent (Fin n))
    (X : Fin m → Ω → Fin n → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (θ : ℝ) (f : ℕ → ℝ)
    (hrow : ∀ (i : Fin m) (ω : Ω),
      let R := c.prepared (rowProcess c false R₀ X i.val ω).1
      Integrable (fun ξ => Real.exp (θ * lowerShift R.val R.2 (X i ξ))) μ ∧
      (∫ ξ, Real.exp (θ * lowerShift R.val R.2 (X i ξ)) ∂μ) ≤ Real.exp (f i.val)) :
    Integrable (fun ω => Real.exp (θ * (rowProcess c false R₀ X m ω).shifts)) μ ∧
    (∫ ω, Real.exp (θ * (rowProcess c false R₀ X m ω).shifts) ∂μ) ≤
      Real.exp (∑ i ∈ Finset.range m, f i) := by
  let w (q : BarrierState (Fin n)) := Real.exp (θ * q.shifts)
  let g := fun z : BarrierState (Fin n) × (Fin n → ℝ) =>
    Real.exp (θ * exactShift false (c.prepared z.1.1) z.2)
  have hw : Measurable w := Real.continuous_exp.measurable.comp
    (measurable_const.mul (show Measurable (fun q : BarrierState (Fin n) => q.shifts) from
      measurable_fst.comp measurable_snd))
  have hg : Measurable g := Real.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_exactShift false).comp
      ((c.measurable_prepared.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))
  have hP (i : ℕ) :
      @Measurable Ω (BarrierState (Fin n)) (rowPast X i) _ (rowProcess c false R₀ X i) := by
    rw [rowProcess_eq_adaptive]
    exact measurable_adaptiveState_past _ (fun _ => c.measurable_step false) _ _ _ _
  have hinit (ω : Ω) : w (rowProcess c false R₀ X 0 ω) = 1 := by
    change Real.exp (θ * 0) = 1
    rw [mul_zero, Real.exp_zero]
  have hfactor (j : Fin m) (ω : Ω) :
      w (rowProcess c false R₀ X (j.val+1) ω) =
      w (rowProcess c false R₀ X j.val ω) * g (rowProcess c false R₀ X j.val ω, X j ω) := by
    simp only [rowProcess, CorrectionRule.process, w, g, CorrectionRule.step, BarrierState.shifts,
      spectralRow, dif_pos j.isLt, Fin.eta, mul_add, Real.exp_add]
  apply weighted_product_on_range X hX hi (rowProcess c false R₀ X) hP w hw
    (fun _ => Real.exp_nonneg _) hinit g hg (fun _ => Real.exp_nonneg _) hfactor f
  intro i ω
  simpa only [g, exactShift, Bool.false_eq_true, if_false] using hrow i ω

end
end SingularValueBounds.KL
