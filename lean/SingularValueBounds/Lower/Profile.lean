import SingularValueBounds.Lower.Area
import SingularValueBounds.TraceBarrier.Correction
import SingularValueBounds.TraceBarrier.Shape

/-! # The trace constraint for lower shifts -/

open Set Filter MeasureTheory
open scoped Topology Matrix
namespace SingularValueBounds.KL
noncomputable section
set_option maxHeartbeats 950000

structure LowerProfile (N : ℝ) where
  height : ℝ → ℝ
  continuous : ContinuousOn height (Icc 1 N)
  nonneg : ∀ s ∈ Icc 1 N, 0 ≤ height s
  ratio : AntitoneOn (fun s => height s / s) (Icc 1 N)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def traceRatio (R : PositiveResolvent ι) : ℝ := R.val.trace / frobenius R.val

lemma traceRatio_mem (R : PositiveResolvent ι) :
    traceRatio R ∈ Icc 1 (Real.sqrt (Fintype.card ι)) := by
  have ht := trace_pos R.2
  have hf := frobenius_pos R.2
  have hn : 0 < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨h, h'⟩ := frobenius_trace_ratio_bounds R.2
  refine ⟨(le_div_iff₀ hf).2 ?_, (div_le_iff₀ hf).2 ?_⟩
  · linarith only [(div_le_one ht).mp h']
  · linarith only [(div_le_div_iff₀ hn ht).mp h]

lemma continuous_traceRatio : Continuous (traceRatio (ι := ι)) :=
  (show Continuous (fun R : PositiveResolvent ι => R.val.trace) by fun_prop).div
    (continuous_frobenius.comp continuous_subtype_val) (fun R => (frobenius_pos R.2).ne')

lemma traceRatio_outward (R : PositiveResolvent ι) :
    MonotoneOn (fun x => traceRatio (outwardState R x)) (Ici 0) := by
  intro x hx y hy hxy
  have hs := traceShape_outward_monotone R hx hy hxy
  have hn : 0 < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  simp only [traceShape, ← div_div, div_le_div_iff_of_pos_right hn] at hs
  exact hs

lemma trace_outward_antitone (R : PositiveResolvent ι) :
    AntitoneOn (fun x => (outwardState R x).val.trace) (Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [outwardState_of_nonneg R hx, outwardState_of_nonneg R hy]
  exact (outward_trace_strictAnti R.2).antitoneOn hx hy hxy

omit [Nonempty ι] in
lemma trace_outward_zero (R : PositiveResolvent ι) : (outwardState R 0).val.trace = R.val.trace := by
  rw [outwardState_of_nonneg R le_rfl, outwardResolvent_zero R.2]

namespace LowerProfile
variable (k : LowerProfile (Real.sqrt (Fintype.card ι))) {a b : ℝ}

/-- The cost is written as trace times a decreasing function of shape. -/
def cost (a : ℝ) (R : PositiveResolvent ι) : ℝ :=
  R.val.trace * (a + k.height (traceRatio R) / traceRatio R)

theorem cost_eq (a : ℝ) (R : PositiveResolvent ι) :
    k.cost a R = a * R.val.trace + frobenius R.val * k.height (traceRatio R) := by
  have ht := trace_pos R.2
  have hf := frobenius_pos R.2
  unfold cost traceRatio
  field_simp

def barrier (ha : 0 ≤ a) (hb : 0 < b) : TraceBarrierCost ι b where
  cost := k.cost a
  continuous := by
    have hh := k.continuous.comp_continuous continuous_traceRatio traceRatio_mem
    exact (show Continuous (fun R : PositiveResolvent ι => R.val.trace) by fun_prop).mul
      (continuous_const.add (hh.div continuous_traceRatio fun R =>
        (zero_lt_one.trans_le (traceRatio_mem R).1).ne'))
  antitone := by
    intro R x hx y hy hxy
    have h := k.ratio (traceRatio_mem _) (traceRatio_mem _) (traceRatio_outward R hx hy hxy)
    exact mul_le_mul (trace_outward_antitone R hx hy hxy) (add_le_add_right h a)
      (add_nonneg ha (div_nonneg (k.nonneg _ (traceRatio_mem _))
        (zero_le_one.trans (traceRatio_mem _).1))) (trace_pos (outwardState R x).2).le
  reachable := by
    intro R
    have h1 : (1 : ℝ) ∈ Icc 1 (Real.sqrt (Fintype.card ι)) :=
      ⟨le_rfl, (traceRatio_mem R).1.trans (traceRatio_mem R).2⟩
    have hh := add_nonneg ha (k.nonneg _ h1)
    obtain ⟨x, hx, he⟩ := constantCost_nonempty R.2 (Real.sqrt (a + k.height 1)) 0 hb
    refine ⟨x, hx, le_trans ?_ he⟩
    rw [regularityCost, Real.sq_sqrt hh, zero_mul, add_zero,
      ← outwardState_of_nonneg R hx, mul_comm (a + k.height 1)]
    have h := k.ratio h1 (traceRatio_mem (outwardState R x)) (traceRatio_mem _).1
    simp only [div_one] at h
    exact mul_le_mul_of_nonneg_left (add_le_add_right h a) (trace_pos (outwardState R x).2).le

end LowerProfile

theorem TraceBarrierCost.cap_at_end {b : ℝ} (C : TraceBarrierCost ι b) (R : PositiveResolvent ι)
    (h : 0 < C.amount R) : b ≤ C.cost (outwardState R (C.amount R)) := by
  have ht := (C.continuous.comp (continuous_outwardState R)).continuousAt
    (x := C.amount R)
  apply ge_of_tendsto (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (C.amount R))))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with x hx hx0
  exact (C.before R (le_of_lt hx0) hx).le

/-- The final trace ratio controls the derivative throughout one correction. -/
theorem outward_amount_bound (R : PositiveResolvent ι) {c : ℝ} (hc : 0 ≤ c) :
    c ≤ traceRatio (outwardState R c) ^ 2 *
      (1 / (outwardState R c).val.trace - 1 / R.val.trace) := by
  let τ := fun x => (outwardState R x).val.trace
  let s := traceRatio (outwardState R c)
  have ht : Continuous τ :=
    (show Continuous (fun Q : PositiveResolvent ι => Q.val.trace) by
      fun_prop).comp (continuous_outwardState R)
  have hpos (x) : 0 < τ x := trace_pos (outwardState R x).2
  let f := fun x => s^2 * (1 / τ x) - x
  have hder (x : ℝ) (hx : x ∈ Ioo 0 c) :
      HasDerivAt f (s^2 * ((frobenius (outwardState R x).val)^2 / (τ x)^2) - 1) x := by
    have he : τ =ᶠ[𝓝 x] (fun y => Matrix.trace (outwardResolvent R.val y)) := by
      filter_upwards [eventually_gt_nhds hx.1] with y hy
      exact congrArg Matrix.trace (outwardState_of_nonneg R hy.le)
    have hd := hasDerivAt_outwardTrace R.2 hx.1.le
    rw [← outwardState_of_nonneg R hx.1.le] at hd
    have hh := ((hd.congr_of_eventuallyEq he).inv (hpos x).ne').const_mul (s^2)
    simpa only [f, one_div, id_eq, neg_neg, Pi.sub_apply] using! hh.sub (hasDerivAt_id x)
  have hmono : MonotoneOn f (Icc 0 c) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c)
    · exact (Continuous.sub (continuous_const.mul
        (continuous_const.div ht (fun x => (hpos x).ne'))) continuous_id).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hder x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hs : traceRatio (outwardState R x) ≤ s :=
        traceRatio_outward R hx.1.le hc hx.2.le
      have hsq := pow_le_pow_left₀ (zero_le_one.trans (traceRatio_mem _).1) hs 2
      have hf := frobenius_pos (outwardState R x).2
      apply sub_nonneg.mpr
      calc
        1 = traceRatio (outwardState R x)^2 *
            ((frobenius (outwardState R x).val)^2 / (τ x)^2) := by
          have ht0 := hpos x
          change 1 = (τ x / frobenius (outwardState R x).val)^2 * _
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hsq (by positivity)
  have h := hmono (show 0 ∈ Icc (0:ℝ) c from ⟨le_rfl,hc⟩) ⟨hc,le_rfl⟩ hc
  dsimp only [f, τ, s] at h
  rw [trace_outward_zero] at h
  linarith only [h]

end
end SingularValueBounds.KL
