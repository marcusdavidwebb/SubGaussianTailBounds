import SingularValueBounds.Manuscript.ResolventUpdate
import SingularValueBounds.Manuscript.ResolventBounds

/-! # Shift comparisons (§3.2)

For the upper edge the rank-one subtraction follows the scalar displacement.
For the lower edge the rank-one addition comes first.
-/

open Matrix Filter Topology Unitary

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ}

variable {R B : (SqMat n)} {s t c ε : ℝ}

variable [NeZero n]

/-- Sherman–Morrison trace gain at the right endpoint of the interval. -/
theorem upper_trace_gain (hR : R.PosDef) (a : Fin n → ℝ) :
    let s := deltaPlus R a
    let S := resolvent R s
    0 < 1 - a ⬝ᵥ S *ᵥ a ∧
    (a ⬝ᵥ (S ^ 2) *ᵥ a) / (1 - a ⬝ᵥ S *ᵥ a) = s * (R * S).trace := by
  obtain ⟨hs, hp, he⟩ := deltaPlus_spec hR a
  let s := deltaPlus R a
  let S := resolvent R s
  have hS : S.PosDef := resolvent_posDef hR hs
  have hi : S⁻¹ + (-1 : ℝ) • vecMulVec a a = R⁻¹ - vecMulVec a a + s • (1 : SqMat n) := by
    rw [show S = resolvent R s from rfl, resolvent_inv hR hs, neg_one_smul]
    abel
  have hx : (S⁻¹ + (-1 : ℝ) • vecMulVec a a).PosDef := hi.symm ▸ hp
  have hd := rank_one_denominator hS a hx
  have ht := rank_one_trace hS a hx
  rw [hi, he, neg_one_mul, neg_one_mul, neg_div, sub_neg_eq_add, ← sub_eq_add_neg] at ht
  rw [neg_one_mul, ← sub_eq_add_neg] at hd
  refine ⟨hd, ?_⟩
  rw [← trace_difference hR (add_scalar_posDef hR.inv hs)]
  exact eq_sub_of_add_eq' ht.symm

/-- Estimate after clearing the two positive denominators. -/
private theorem upper_scalar {f q b h g : ℝ} (hf : 0 < f) (hs : 0 ≤ s) (hd : 0 < 1 - q)
    (he : b / (1 - q) = s * h) (hl : f ^ 2 ≤ (1 + s * f) * h) (hg : b ≤ g) :
    (1 - (q + b / f)) * s ≤ g / f ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hf)]
  have hb := (div_eq_iff hd.ne').mp he
  calc
    _ = s * (1 - q) * f ^ 2 - s * f * b := by field_simp; ring
    _ ≤ s * (1 - q) * ((1 + s * f) * h) - s * f * b :=
      sub_le_sub (mul_le_mul_of_nonneg_left hl (mul_nonneg hs hd.le)) le_rfl
    _ = b := by rw [hb]; ring
    _ ≤ g := hg

theorem shift_comparison_plus (hR : R.PosDef) (a : Fin n → ℝ) (hs : 0 ≤ s)
    (hd : s ≤ deltaPlus R a) : (1 - V R s a) * deltaPlus R a ≤ U R a := by
  have hδ := (deltaPlus_spec hR a).1
  obtain ⟨hp, he⟩ := upper_trace_gain hR a
  have hq := (resolvent_square_order hR (le_refl 0) hδ).2
  rw [resolvent_zero hR] at hq
  have hv := V_antitone hR a hs hd
  calc
    _ ≤ (1 - V R (deltaPlus R a) a) * deltaPlus R a :=
      mul_le_mul_of_nonneg_right (by linarith) hδ
    _ ≤ _ := upper_scalar (fro_pos hR) hδ hp he (trace_product_lower hR hδ) (row_quad_mono hq a)

omit [NeZero n] in
/-- Trace decrease when the row is added before the scalar shift. -/
theorem lower_trace_loss (hR : R.PosDef) (a : Fin n → ℝ) :
    R.trace - ((R⁻¹ + vecMulVec a a)⁻¹).trace =
      (a ⬝ᵥ (R ^ 2) *ᵥ a) / (1 + a ⬝ᵥ R *ᵥ a) := by
  have hp : (R⁻¹ + (1 : ℝ) • vecMulVec a a).PosDef := by
    rw [one_smul]
    exact hR.inv.add_posSemidef (row_outer_psd a)
  have h := rank_one_trace hR a hp
  rw [one_smul, one_mul, one_mul] at h
  rw [h, sub_sub_cancel]

/-- After the rank-one update the trace increase caused by the negative
displacement is bounded using the original Frobenius norm. -/
theorem lower_trace_estimate (hR : R.PosDef) (a : Fin n → ℝ) :
    (1 - deltaMinus R a * fro R) * (R.trace - ((R⁻¹ + vecMulVec a a)⁻¹).trace) ≤
      deltaMinus R a * fro R ^ 2 := by
  obtain ⟨hs, hp, he⟩ := deltaMinus_spec hR a
  let T := R⁻¹ + vecMulVec a a
  have hT : T.PosDef := hR.inv.add_posSemidef (row_outer_psd a)
  have hle : (R - T⁻¹).PosSemidef := by
    have h := pd_inverse_anti hR.inv hT (by simpa [T] using row_outer_psd a)
    rwa [pd_inv_inv hR] at h
  have hb := fro_sq_mono hR hT.inv hle
  have hx : (T⁻¹⁻¹ + -deltaMinus R a • (1 : SqMat n)).PosDef := by
    rw [pd_inv_inv hT, neg_smul, ← sub_eq_add_neg]
    exact hp
  have hr : (resolvent T⁻¹ (-deltaMinus R a)).trace = R.trace := by
    rw [resolvent, pd_inv_inv hT, neg_smul, ← sub_eq_add_neg]
    exact he
  have ht := trace_difference hT.inv hx
  rw [hr] at ht
  have hu := (trace_product_upper hT.inv hs hx hb (fro_pos hR).le).trans hb
  have hz : R.trace - (T⁻¹).trace =
      deltaMinus R a * (T⁻¹ * resolvent T⁻¹ (-deltaMinus R a)).trace := by linarith
  rw [hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu hs

/-- The lower comparison in its factored form, including large shifts. -/
theorem shift_comparison_minus_factored (hR : R.PosDef) (a : Fin n → ℝ) :
    (1 - deltaMinus R a * fro R) * U R a ≤ deltaMinus R a * (1 + a ⬝ᵥ R *ᵥ a) := by
  have hd := (deltaMinus_spec hR a).1
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (row_quadratic_nonneg hR a)
  have hf := sq_pos_of_pos (fro_pos hR)
  by_cases hh : 1 ≤ deltaMinus R a * fro R
  · have hq : 0 ≤ a ⬝ᵥ (R ^ 2) *ᵥ a := by
      simpa only [star_trivial] using (hR.posSemidef.pow 2).dotProduct_mulVec_nonneg a
    have hu := div_nonneg hq hf.le
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hu).trans (mul_nonneg hd hp.le)
  · have ht := lower_trace_estimate hR a
    rw [lower_trace_loss hR a, ← mul_div_assoc, div_le_iff₀ hp] at ht
    rw [U, ← mul_div_assoc, div_le_iff₀ hf]
    exact ht.trans_eq (by ring)

theorem shift_comparison_minus (hR : R.PosDef) (a : Fin n → ℝ) :
    U R a ≤ (1 + V R 0 a) * deltaMinus R a := by
  have hv : V R 0 a = a ⬝ᵥ R *ᵥ a + fro R * U R a := by
    rw [V, resolvent_zero hR, U]
    have hf := fro_pos hR
    field_simp
  rw [hv]
  linarith [shift_comparison_minus_factored hR a]

end SubGaussian.Manuscript
