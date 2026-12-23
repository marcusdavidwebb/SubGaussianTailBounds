import SingularValueBounds.KL.Barrier.MixedCorrections

/-! Measurable corrections for continuous costs that decrease under outward motion. -/

open Set Filter MeasureTheory
open scoped Matrix Topology

namespace SingularValueBounds.KL

noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- An outward-decreasing cost with a reachable cap. -/
structure TraceBarrierCost (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (b : ℝ) where
  cost : PositiveResolvent ι → ℝ
  continuous : Continuous cost
  antitone : ∀ R, AntitoneOn (fun ω => cost (outwardState R ω)) (Ici 0)
  reachable : ∀ R, ∃ ω, 0 ≤ ω ∧ cost (outwardState R ω) ≤ b

namespace TraceBarrierCost

variable {b : ℝ} (C : TraceBarrierCost ι b)

def amount (R : PositiveResolvent ι) : ℝ :=
  leastCorrection (fun ω => C.cost (outwardState R ω)) b

lemma spec (R : PositiveResolvent ι) :
    0 ≤ C.amount R ∧ C.cost (outwardState R (C.amount R)) ≤ b :=
  leastCorrection_mem (C.continuous.comp (continuous_outwardState R)).continuousOn (C.reachable R)

lemma le_iff (R : PositiveResolvent ι) {x : ℝ} :
    C.amount R ≤ x ↔ 0 ≤ x ∧ C.cost (outwardState R x) ≤ b :=
  leastCorrection_le_iff (C.continuous.comp (continuous_outwardState R)).continuousOn
    (C.antitone R) (C.reachable R)

lemma before (R : PositiveResolvent ι) {x : ℝ} (hx : 0 ≤ x) (h : x < C.amount R) :
    b < C.cost (outwardState R x) :=
  lt_of_not_ge fun hc => h.not_ge ((C.le_iff R).2 ⟨hx, hc⟩)

theorem measurable_amount : Measurable C.amount := by
  apply measurable_of_Iic
  intro x
  have hm : Measurable (fun R : PositiveResolvent ι => C.cost (outwardState R x)) :=
    Measurable.comp (f := fun R : PositiveResolvent ι => outwardState R x)
      (g := C.cost) C.continuous.measurable
      (Measurable.comp (f := fun R : PositiveResolvent ι => (R,x))
        (g := fun z : PositiveResolvent ι × ℝ => outwardState z.1 z.2)
        (measurable_outwardState (ι := ι)) (measurable_id.prodMk measurable_const))
  have he : C.amount ⁻¹' Iic x = {R | 0 ≤ x ∧ C.cost (outwardState R x) ≤ b} := by
    ext R
    exact C.le_iff R
  rw [he]
  by_cases hx : 0 ≤ x
  · simpa only [hx, true_and] using measurableSet_le hm measurable_const
  · simp only [hx, false_and, Set.ofPred_false, MeasurableSet.empty]

def rule : CorrectionRule ι where
  amount := C.amount
  measurable := C.measurable_amount
  nonneg R := (C.spec R).1

lemma prepared (R : PositiveResolvent ι) : C.rule.prepared R = outwardState R (C.amount R) := by
  apply Subtype.ext
  exact (outwardState_of_nonneg R (C.spec R).1).symm

lemma cap (R : PositiveResolvent ι) : C.cost (C.rule.prepared R) ≤ b := by
  rw [C.prepared]
  exact (C.spec R).2

/-- The decrease of any admissible trace potential pays for one correction. -/
theorem amount_le_potential (R : PositiveResolvent ι)
    (B k : ℝ → ℝ) (hB : ContinuousOn B (Ioi 0))
    (hd : ∀ Q : PositiveResolvent ι, Matrix.trace Q.1 ≤ Matrix.trace R.1 →
      b < C.cost Q → HasDerivAt B (k (Matrix.trace Q.1)) (Matrix.trace Q.1))
    (hk : ∀ Q : PositiveResolvent ι, Matrix.trace Q.1 ≤ Matrix.trace R.1 →
      b < C.cost Q → 1 ≤ k (Matrix.trace Q.1) * (frobenius Q.1)^2) :
    C.amount R ≤ B (Matrix.trace R.1) -
      B (Matrix.trace (outwardState R (C.amount R)).1) := by
  let c := C.amount R
  let τ := fun x => Matrix.trace (outwardState R x).1
  have hcn : 0 ≤ c := (C.spec R).1
  have hτ (x : ℝ) (hx : 0 ≤ x) : τ x ≤ Matrix.trace R.1 := by
    dsimp [τ]
    rw [outwardState_of_nonneg R hx]
    simpa only [outwardResolvent_zero R.2] using
      (outward_trace_strictAnti R.2).antitoneOn (show 0 ∈ Ici (0 : ℝ) by simp) hx hx
  have ht : Continuous τ :=
    (show Continuous (fun Q : PositiveResolvent ι => Matrix.trace Q.1) by
      fun_prop).comp (continuous_outwardState R)
  have hcont : Continuous (fun x => x+B (τ x)) :=
    continuous_id.add (hB.comp_continuous ht (fun x => trace_pos (outwardState R x).2))
  have hder (x : ℝ) (hx : x ∈ Ioo 0 c) :
      HasDerivAt (fun x => x+B (τ x)) (1 - k (τ x) * (frobenius (outwardState R x).1)^2) x := by
    have he : τ =ᶠ[𝓝 x] (fun y => Matrix.trace (outwardResolvent R.1 y)) := by
      filter_upwards [eventually_gt_nhds hx.1] with y hy
      exact congrArg Matrix.trace (outwardState_of_nonneg R hy.le)
    have hder := hasDerivAt_outwardTrace R.2 hx.1.le
    rw [← outwardState_of_nonneg R hx.1.le] at hder
    have hder := hder.congr_of_eventuallyEq he
    have hdB := hd _ (hτ x hx.1.le) (C.before R hx.1.le hx.2)
    simpa only [id_eq, mul_neg, sub_eq_add_neg, Function.comp_apply, Pi.add_apply] using!
      (hasDerivAt_id x).add (hdB.comp x hder)
  have hanti : AntitoneOn (fun x => x+B (τ x)) (Icc 0 c) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 c)
    · exact hcont.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hder x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hh := hk _ (hτ x hx.1.le) (C.before R hx.1.le hx.2)
      exact sub_nonpos.mpr hh
  have hh := hanti (show 0 ∈ Icc (0 : ℝ) c from ⟨le_rfl,hcn⟩)
    (show c ∈ Icc (0 : ℝ) c from ⟨hcn,le_rfl⟩) hcn
  have he : τ 0 = Matrix.trace R.1 := by simp [τ, outwardState, outwardResolvent_zero R.2]
  change c+B (τ c) ≤ 0+B (τ 0) at hh
  rw [he,zero_add] at hh
  dsimp [c,τ] at hh ⊢
  linarith

/-- Telescoping the potential pays for all corrections, since row updates preserve trace. -/
theorem process_outward_le_potential (upper : Bool) (R₀ : PositiveResolvent ι)
    (x : ℕ → ι → ℝ) (m : ℕ) (B k : ℝ → ℝ) (hB : ContinuousOn B (Ioi 0))
    (hB0 : ∀ t, 0 < t → t ≤ Matrix.trace R₀.1 → 0 ≤ B t)
    (hd : ∀ Q : PositiveResolvent ι, Matrix.trace Q.1 ≤ Matrix.trace R₀.1 →
      b < C.cost Q → HasDerivAt B (k (Matrix.trace Q.1)) (Matrix.trace Q.1))
    (hk : ∀ Q : PositiveResolvent ι, Matrix.trace Q.1 ≤ Matrix.trace R₀.1 →
      b < C.cost Q → 1 ≤ k (Matrix.trace Q.1) * (frobenius Q.1)^2) :
    (C.rule.process upper R₀ x m).outward ≤ B (Matrix.trace R₀.1) := by
  let q := C.rule.traceChain upper R₀ x m
  have hτ (i : ℕ) (hi : i ≤ m) : Matrix.trace (q.R i) ≤ Matrix.trace R₀.1 := by
    simpa only [q,CorrectionRule.traceChain,CorrectionRule.process,BarrierState.R] using
      q.trace_antitone (show 0 ∈ Iic m by simp) (show i ∈ Iic m from hi) (Nat.zero_le i)
  have hstep (i : ℕ) (hi : i < m) : q.amount i ≤
      B (Matrix.trace (q.R i))-B (Matrix.trace (q.R (i+1))) := by
    rw [q.trace_next i hi]
    let R : PositiveResolvent ι := ⟨q.R i,q.positive i hi.le⟩
    have hs := C.amount_le_potential R B k hB
      (fun Q hQ => hd Q (hQ.trans (hτ i hi.le)))
      (fun Q hQ => hk Q (hQ.trans (hτ i hi.le)))
    change C.amount R ≤ B (Matrix.trace R.1) -
      B (Matrix.trace (outwardResolvent R.1 (C.amount R)))
    rw [← outwardState_of_nonneg R (C.spec R).1]
    exact hs
  have ht := q.total_le_potential B hstep
  have hn := hB0 _ (trace_pos (q.positive m le_rfl)) (hτ m le_rfl)
  rw [C.rule.process_outward]
  change ∑ i ∈ Finset.range m,q.amount i ≤ _
  have he : Matrix.trace (q.R 0) = Matrix.trace R₀.1 := rfl
  rw [he] at ht
  linarith

end TraceBarrierCost

end
end SingularValueBounds.KL
