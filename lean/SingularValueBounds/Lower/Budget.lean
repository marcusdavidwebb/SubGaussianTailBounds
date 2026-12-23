import SingularValueBounds.Lower.Profile
import SingularValueBounds.KL.Barrier.Initialization

/-! # Telescoping the remaining area, including the final spectral gap -/
open Set MeasureTheory
namespace SingularValueBounds.KL.LowerProfile
noncomputable section
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (k : LowerProfile (Real.sqrt (Fintype.card ι))) {a b : ℝ}

/-- Retaining the negative reciprocal term credits the final gap. -/
def potential {N : ℝ} (p : LowerProfile N) (a b t : ℝ) :=
  2 * remainingArea p.height N (b/t-a) / b - 1/t

theorem amount_le_drop (ha : 0 ≤ a) (hb : 0 < b) (R : PositiveResolvent ι) :
    (k.barrier ha hb).amount R ≤ k.potential a b R.val.trace -
      k.potential a b (outwardState R ((k.barrier ha hb).amount R)).val.trace := by
  let C := k.barrier ha hb
  let c := C.amount R
  let Q := outwardState R c
  let s := traceRatio Q
  have ht := trace_pos R.2
  have hu := trace_pos Q.2
  have hcn : 0 ≤ c := (C.spec R).1
  rcases hcn.eq_or_lt with hzero | hpos
  · change c ≤ _ - k.potential a b (outwardState R c).val.trace
    rw [← hzero, trace_outward_zero, sub_self]
  have htu : Q.val.trace ≤ R.val.trace := by
    rw [← trace_outward_zero R]
    exact trace_outward_antitone R (show (0:ℝ) ∈ Ici 0 by simp) hcn hcn
  have hcap : b ≤ Q.val.trace * (a + k.height s / s) := C.cap_at_end R hpos
  have ha' : (b / Q.val.trace - a) * s ≤ k.height s := by
    have h := (div_le_iff₀' hu).mpr hcap
    apply (le_div_iff₀ (zero_lt_one.trans_le (traceRatio_mem Q).1)).mp
    linarith only [h]
  have hdrop := remainingArea_drop k.continuous k.ratio (traceRatio_mem Q)
    (sub_le_sub_right (div_le_div_of_nonneg_left hb.le hu htu) a) ha'
  have hc : c ≤ s ^ 2 * (1/Q.val.trace - 1/R.val.trace) := outward_amount_bound R hcn
  change c ≤ k.potential a b R.val.trace - k.potential a b Q.val.trace
  apply hc.trans
  apply (mul_le_mul_iff_left₀ hb).mp
  unfold potential
  change (traceRatio Q)^2 * _ * b ≤ _
  simp only [sub_mul, div_mul_cancel₀ _ hb.ne']
  simp only [div_eq_mul_inv] at hdrop ⊢
  linarith only [hdrop]

theorem process_budget (ha : 0 < a) (hb : 0 < b) {u : ℝ} (hu : 0 < u)
    (hu' : u = a * (Fintype.card ι) / b) (x : ℕ → ι → ℝ) (m : ℕ) :
    let q := (k.barrier ha.le hb).rule.process false (scalarResolvent u hu) x m
    u + q.outward - 1/q.R.trace ≤
      (a * ((Fintype.card ι:ℝ) - 1) +
        2 * ∫ s in (1:ℝ)..Real.sqrt (Fintype.card ι), k.height s) / b := by
  intro q
  let c := (k.barrier ha.le hb).rule
  let T := c.traceChain false (scalarResolvent u hu) x m
  have hstep (i) (hi : i < m) : T.amount i ≤
      k.potential a b (T.R i).trace - k.potential a b (T.R (i+1)).trace := by
    rw [T.trace_next i hi]
    let R : PositiveResolvent ι := ⟨T.R i, T.positive i hi.le⟩
    have h := k.amount_le_drop ha.le hb R
    rw [outwardState_of_nonneg R ((k.barrier ha.le hb).spec R).1] at h
    exact h
  have hsum := T.total_le_potential _ hstep
  have he : q.outward = ∑ i ∈ Finset.range m, T.amount i :=
    c.process_outward false _ x m
  rw [← he] at hsum
  have ht : (T.R 0).trace = b/a := by
    change (scalarResolvent (ι := ι) u hu).val.trace = _
    rw [scalarResolvent_trace, hu']
    have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp
  have hN := (traceRatio_mem q.1).1.trans (traceRatio_mem q.1).2
  have hlast : T.R m = q.R := rfl
  have h0 : b/(b/a) - a = 0 := by field_simp; ring
  unfold potential at hsum
  rw [ht, hlast, h0, remainingArea_zero hN k.nonneg] at hsum
  have hpos := div_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    (remainingArea_nonneg k.height hN (b / q.R.trace - a))) hb.le
  have hr : 1/(b/a) = a/b := by field_simp
  rw [hr] at hsum
  rw [hu', add_div, mul_sub, mul_one, sub_div]
  linarith only [hsum, hpos]

end
end SingularValueBounds.KL.LowerProfile
