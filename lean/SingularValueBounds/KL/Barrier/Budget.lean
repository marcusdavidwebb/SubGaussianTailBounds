import SingularValueBounds.KL.Barrier.Corrections

/-! # Pathwise trace budgets
A finite trace history lets one bound the total correction by a telescoping sum. -/
open Set Filter MeasureTheory
open scoped BigOperators Matrix Topology
namespace SingularValueBounds.KL
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Finite trace histories: the next row preserves the corrected trace. -/
structure CorrectionTraceChain (m : ℕ) where
  R : ℕ → Matrix ι ι ℝ
  positive : ∀ i ≤ m, (R i).PosDef
  amount : ℕ → ℝ
  nonneg : ∀ i < m, 0 ≤ amount i
  trace_next : ∀ i < m,
    Matrix.trace (R (i+1)) = Matrix.trace (outwardResolvent (R i) (amount i))

namespace CorrectionTraceChain
variable {m : ℕ} (q : CorrectionTraceChain (ι := ι) m)

lemma trace_antitone : AntitoneOn (fun i => Matrix.trace (q.R i)) (Set.Iic m) := by
  have hstep (i : ℕ) (hi : i < m) : Matrix.trace (q.R (i+1)) ≤ Matrix.trace (q.R i) := by
    rw [q.trace_next i hi]
    simpa only [outwardResolvent_zero (q.positive i hi.le)] using
      (outward_trace_strictAnti (q.positive i hi.le)).antitoneOn
        (show 0 ∈ Ici (0 : ℝ) by simp) (q.nonneg i hi) (q.nonneg i hi)
  intro i hi j hj hij
  change i ≤ m at hi
  change j ≤ m at hj
  revert hj
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j hij ih =>
      intro hj
      exact (hstep j (by omega)).trans (ih (by omega))

/-- The open trace intervals of separate corrections are disjoint. -/
lemma trace_intervals_disjoint {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i < j) :
    Disjoint (Ioo (Matrix.trace (q.R (i+1))) (Matrix.trace (q.R i)))
      (Ioo (Matrix.trace (q.R (j+1))) (Matrix.trace (q.R j))) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h := q.trace_antitone (show i+1 ∈ Iic m from hi)
    (show j ∈ Iic m from hj.le) hij
  linarith [hx.1, hy.2]

omit [Nonempty ι] in
/-- Any per-correction trace potential bound telescopes pathwise. -/
theorem total_le_potential (B : ℝ → ℝ)
    (hstep : ∀ i < m, q.amount i ≤ B (Matrix.trace (q.R i)) - B (Matrix.trace (q.R (i+1)))) :
    ∑ i ∈ Finset.range m, q.amount i ≤ B (Matrix.trace (q.R 0)) - B (Matrix.trace (q.R m)) := by
  calc
    _ ≤ ∑ i ∈ Finset.range m,
        (B (Matrix.trace (q.R i))-B (Matrix.trace (q.R (i+1)))) :=
      Finset.sum_le_sum (fun i hi => hstep i (Finset.mem_range.mp hi))
    _ = _ := by rw [Finset.sum_range_sub']

end CorrectionTraceChain
end
end SingularValueBounds.KL
