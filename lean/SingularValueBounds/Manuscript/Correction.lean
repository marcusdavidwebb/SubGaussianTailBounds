import SingularValueBounds.Manuscript.ResolventRoot

/-! # Least potential correction and trace loss (§2)

The positive part of the balancing root is precisely the least nonnegative
correction. The loss estimate uses the inverse identity and a common basis.
-/

open Matrix Filter Topology Unitary

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ}

variable {R B : (SqMat n)} {s t c ε : ℝ}

/-- The resolvent identity includes the zero displacement. -/
theorem resolvent_identity (hR : R.PosDef) (hs : (R⁻¹ + s • (1 : SqMat n)).PosDef) :
    R - resolvent R s = s • (R * resolvent R s) := by
  have he : (R⁻¹ + s • (1 : SqMat n)) * resolvent R s = 1 :=
    mul_nonsing_inv _ (det_unit hs)
  have h := congrArg (fun A => R * A) he
  rw [← Matrix.mul_assoc, mul_add, mul_nonsing_inv _ (det_unit hR), Matrix.mul_smul,
    mul_one, add_mul, one_mul, Matrix.smul_mul] at h
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact h.symm)

theorem trace_difference (hR : R.PosDef) (hs : (R⁻¹ + s • (1 : SqMat n)).PosDef) :
    R.trace - (resolvent R s).trace = s * (R * resolvent R s).trace := by
  rw [← trace_sub, resolvent_identity hR hs, trace_smul, smul_eq_mul]

theorem trace_loss (hR : R.PosDef) (hs : 0 ≤ s) :
    s * fro (resolvent R s) ^ 2 ≤ R.trace - (resolvent R s).trace := by
  rw [trace_difference hR (add_scalar_posDef hR.inv hs),
    ← trace_sq_eq_fro_sq (resolvent_posDef hR hs).isHermitian]
  apply mul_le_mul_of_nonneg_left _ hs
  rw [basisDiag_spectral hR.isHermitian, resolvent_basisDiag _ hR.eigenvalues_pos hs,
    basisDiag_sq, basisDiag_mul, basisDiag_trace, basisDiag_trace]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hR.eigenvalues_pos i
  have hp := add_pos_of_pos_of_nonneg (inv_pos.mpr hi) hs
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr hp).le
  exact (inv_anti₀ (inv_pos.mpr hi) (le_add_of_nonneg_right hs)).trans_eq (inv_inv _)

variable [NeZero n]

def correction (c ε : ℝ) (R : SqMat n) : ℝ := by
  classical
  exact if R.PosDef then max 0 (balance c ε R⁻¹) else 0

theorem correction_le_iff (hc : 0 < c) (he : 0 < ε) (hR : R.PosDef) :
    correction c ε R ≤ s ↔ 0 ≤ s ∧ potential c (resolvent R s) ≤ ε := by
  obtain ⟨hp, h⟩ := balance_spec hc.le hR.inv.isHermitian he
  rw [correction, if_pos hR, max_le_iff]
  refine and_congr_right fun hs => ?_
  exact ((profile_strictAnti hc.le hR.inv.isHermitian).le_iff_ge
    (add_scalar_posDef hR.inv hs) hp).symm.trans (by rw [h]; rfl)

theorem correction_spec (hc : 0 < c) (he : 0 < ε) (hR : R.PosDef) :
    0 ≤ correction c ε R ∧ potential c (resolvent R (correction c ε R)) ≤ ε ∧
    (0 < correction c ε R → potential c (resolvent R (correction c ε R)) = ε) := by
  obtain ⟨hn, hb⟩ := (correction_le_iff hc he hR).mp le_rfl
  refine ⟨hn, hb, fun h => ?_⟩
  rw [correction, if_pos hR] at h ⊢
  rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le]
  exact (balance_spec hc.le hR.inv.isHermitian he).2

theorem correction_zero_iff (hc : 0 < c) (he : 0 < ε) (hR : R.PosDef) :
    correction c ε R = 0 ↔ potential c R ≤ ε := by
  rw [le_antisymm_iff, correction_le_iff hc he hR, resolvent_zero hR]
  simp [(correction_spec hc he hR).1]

theorem continuousOn_correction (hc : 0 < c) (he : 0 < ε) :
    ContinuousOn (correction (n := n) c ε) {R | R.PosDef} := by
  intro R hR
  change R.PosDef at hR
  have hi : Tendsto Inv.inv (𝓝[{A : SqMat n | A.PosDef}] R) (𝓝 R⁻¹) :=
    (continuousAt_inv_pd hR).continuousWithinAt
  have hm : ∀ᶠ A in 𝓝[{A : SqMat n | A.PosDef}] R, (A⁻¹).IsHermitian := by
    filter_upwards [self_mem_nhdsWithin] with A (hA : A.PosDef)
    exact hA.inv.isHermitian
  unfold ContinuousWithinAt
  rw [correction, if_pos hR]
  refine (tendsto_const_nhds.max (tendsto_balance hc.le hR.inv.isHermitian he hi
    tendsto_const_nhds hm)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with A (hA : A.PosDef)
  simp [correction, hA]

theorem measurable_correction (hc : 0 < c) (he : 0 < ε) :
    Measurable (correction (n := n) c ε) := by
  classical
  have h := (continuousOn_correction (n := n) hc he).measurable_piecewise
    (continuous_const (y := (0 : ℝ))).continuousOn measurableSet_posDef
  convert h using 1
  funext R
  by_cases hR : R.PosDef <;> simp [Set.piecewise, hR, correction]

end SubGaussian.Manuscript
