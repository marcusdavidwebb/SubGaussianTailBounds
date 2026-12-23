import SingularValueBounds.Manuscript.Budget
import SingularValueBounds.Manuscript.Correction
import SingularValueBounds.Manuscript.Iteration
import SingularValueBounds.Manuscript.Shifts
import SingularValueBounds.Manuscript.Spectrum

/-! # §2, constructing the barriers

The state consists of the current resolvent, the cumulative trace-preserving
shift, and the cumulative least correction. Taking the newest index first
lets the same induction construct and bound either trajectory.
-/

open Matrix Real
noncomputable section
namespace SubGaussian.Manuscript

variable {m n : ℕ} {c ε : ℝ} {R : SqMat n}

abbrev State (n : ℕ) := SqMat n × ℝ × ℝ

def start (n : ℕ) (c ε : ℝ) : State n := (initialR n c ε, 0, 0)

/-- Inverse of the provisional resolvent, before correction. -/
def update (upper : Bool) (R : SqMat n) (a : Fin n → ℝ) (d : ℝ) : SqMat n :=
  if upper then R⁻¹ - vecMulVec a a + d • (1 : SqMat n)
  else R⁻¹ + vecMulVec a a - d • (1 : SqMat n)

/-- Totalised matrix inversion is measurable over the reals, even off the
domain on which the resolvent identities will be used. -/
theorem measurable_inverse : Measurable (fun A : SqMat n => A⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

theorem update_gap {H : SqMat n} {S b : ℝ} {upper : Bool}
    (h : R⁻¹ = gap upper H S b) (a : Fin n → ℝ) (d w : ℝ) :
    update upper R a d + w • (1 : SqMat n) =
      gap upper (H + vecMulVec a a) (S+d) (b+w) := by
  cases upper <;> simp only [update, h, gap, Bool.false_eq_true, ↓reduceIte,
    sub_smul, add_smul] <;> abel

variable [NeZero n]

def shift (upper : Bool) (R : SqMat n) (a : Fin n → ℝ) :=
  if upper then deltaPlus R a else deltaMinus R a

theorem shift_spec (upper : Bool) (hR : R.PosDef) (a : Fin n → ℝ) :
    0 ≤ shift upper R a ∧ (update upper R a (shift upper R a)).PosDef ∧
    ((update upper R a (shift upper R a))⁻¹).trace = R.trace := by
  cases upper
  · exact deltaMinus_spec hR a
  · exact deltaPlus_spec hR a

def advance (upper : Bool) (c ε : ℝ) (z : State n) (a : Fin n → ℝ) : State n :=
  let d := shift upper z.1 a
  let T := (update upper z.1 a d)⁻¹
  let w := correction c ε T
  (resolvent T w, z.2.1 + d, z.2.2 + w)

/-- The update uses fixed matrix algebra and the two measurable root maps.
The eigenbasis used in pointwise estimates never enters this map. -/
theorem measurable_advance (upper : Bool) (hc : 0 < c) (he : 0 < ε) :
    Measurable (Function.uncurry (advance (n := n) upper c ε)) := by
  let P := State n × (Fin n → ℝ)
  have hR : Measurable (fun y : P => y.1.1) := measurable_fst.fst
  have ha : Measurable (fun y : P => vecMulVec y.2 y.2) :=
    (continuous_snd.matrix_vecMulVec continuous_snd).measurable
  have hd : Measurable (fun y : P => shift upper y.1.1 y.2) := by
    cases upper
    · exact measurable_deltaMinus.comp (hR.prodMk measurable_snd)
    · exact measurable_deltaPlus.comp (hR.prodMk measurable_snd)
  have ht : Measurable (fun y : P => (update upper y.1.1 y.2
      (shift upper y.1.1 y.2))⁻¹) := by
    apply measurable_inverse.comp
    cases upper
    · exact ((measurable_inverse.comp hR).add ha).sub (hd.smul measurable_const)
    · exact ((measurable_inverse.comp hR).sub ha).add (hd.smul measurable_const)
  have hw := (measurable_correction hc he).comp ht
  exact (measurable_inverse.comp ((measurable_inverse.comp ht).add (hw.smul
    (measurable_const (a := (1 : SqMat n)))))).prodMk
    ((measurable_fst.snd.fst.add hd).prodMk (measurable_fst.snd.snd.add hw))

/-- Invariant of every prefix, including the partially telescoped cost. -/
structure Barrier (upper : Bool) (c ε : ℝ) (H : SqMat n) (z : State n) : Prop where
  pd : z.1.PosDef
  potential_le : potential c z.1 ≤ ε
  inverse : z.1⁻¹ = gap upper H z.2.1 (distance n c ε + z.2.2)
  nonneg : 0 ≤ z.2.1
  cost : z.2.2 ≤ c^2 * (1/(ε - (initialR n c ε).trace) - 1/(ε - z.1.trace))

theorem start_barrier (upper : Bool) (hc : 0 < c) (he : 0 < ε) :
    Barrier upper c ε 0 (start n c ε) := by
  refine ⟨initialR_pos hc he, (initial_potential hc he).le, ?_, le_rfl, ?_⟩
  · cases upper <;> simp [start, gap, initialR_inv hc he]
  · simp [start]

theorem advance_barrier {upper : Bool} {H : SqMat n} {z : State n}
    (hc : 0 < c) (he : 0 < ε) (h : Barrier upper c ε H z) (a : Fin n → ℝ) :
    Barrier upper c ε (H + vecMulVec a a) (advance upper c ε z a) := by
  let d := shift upper z.1 a
  let B := update upper z.1 a d
  let T := B⁻¹
  let w := correction c ε T
  let R' := resolvent T w
  obtain ⟨hd, hB, htr⟩ := shift_spec upper h.pd a
  have hT : T.PosDef := hB.inv
  obtain ⟨hw, hpot, heq⟩ := correction_spec hc he hT
  have hp : R'.PosDef := resolvent_posDef hT hw
  refine ⟨hp, hpot, ?_, add_nonneg h.nonneg hd, ?_⟩
  · change R'⁻¹ = gap upper _ (z.2.1 + d) (distance n c ε + (z.2.2 + w))
    rw [show R'⁻¹ = B + w • (1 : SqMat n) from
      (resolvent_inv hT hw).trans (by rw [show T⁻¹ = B from pd_inv_inv hB]),
      ← add_assoc (distance n c ε)]
    exact update_gap h.inverse a d w
  · have hl : w * fro R'^2 ≤ (ε - R'.trace) - (ε - z.1.trace) := by
      have hl' : w * fro R'^2 ≤ T.trace - R'.trace := trace_loss hT hw
      linarith [show T.trace = z.1.trace from htr]
    have hcost := correction_cost (c := c) (slack_bounds hc h.pd h.potential_le).1
      (slack_bounds hc hp hpot).1 hw hl (fun hpos => by
        have ht : R'.trace + c * fro R' = ε := heq hpos
        linarith)
    change z.2.2 + w ≤ c^2 * (1/(ε - (initialR n c ε).trace) - 1/(ε - R'.trace))
    linarith [h.cost]

/-- Construct the full trajectory by induction over the selected rows. -/
theorem construct_barriers (upper : Bool) (hc : 0 < c) (he : 0 < ε)
    (x : Fin m → Fin n → ℝ) (l : List (Fin m)) :
    Barrier upper c ε (gram x l) (walk (advance upper c ε) (start n c ε) x l) := by
  induction l with
  | nil => exact start_barrier upper hc he
  | cons i l ih =>
    rw [gram_cons, walk]
    exact advance_barrier hc he ih (x i)

omit [NeZero n] in
theorem barrier_separation {upper : Bool} {H : SqMat n} {z : State n}
    (h : Barrier upper c ε H z) :
    (gap upper H z.2.1 (distance n c ε + z.2.2)).PosDef := h.inverse ▸ h.pd.inv

theorem sum_corrections {upper : Bool} {H : SqMat n} {z : State n}
    (hc : 0 < c) (he : 0 < ε) (h : Barrier upper c ε H z) :
    z.2.2 ≤ c * √n / ε :=
  correction_sum hc he (slack_bounds hc h.pd h.potential_le).1
    (slack_bounds hc h.pd h.potential_le).2.le h.cost

end SubGaussian.Manuscript
