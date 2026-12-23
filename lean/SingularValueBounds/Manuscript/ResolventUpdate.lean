import SingularValueBounds.Manuscript.Shifts

/-! # Rank-one update for the two trace comparisons (§3.2)

This is the Sherman–Morrison computation used in Srivastava and Vershynin,
Ann. Probab. 41 (2013), Lemma 3.3. We check the sign of the denominator
directly, including the zero vector.
-/

open Matrix Filter Topology Unitary

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ}

variable {R B : (SqMat n)} {s t c ε : ℝ}

theorem row_quadratic_nonneg (hR : R.PosDef) (a : Fin n → ℝ) :
    0 ≤ a ⬝ᵥ R *ᵥ a := by
  simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg a

theorem rank_one_denominator (hR : R.PosDef) (a : Fin n → ℝ)
    (hp : (R⁻¹ + s • vecMulVec a a).PosDef) : 0 < 1 + s * (a ⬝ᵥ R *ᵥ a) := by
  by_cases ha : a = 0
  · simp [ha]
  have hq := hR.dotProduct_mulVec_pos ha
  rw [star_trivial] at hq
  have hn : R *ᵥ a ≠ 0 := by
    intro h
    rw [h, dotProduct_zero] at hq
    exact lt_irrefl _ hq
  have ht := hp.dotProduct_mulVec_pos hn
  have hv : vecMulVec a a *ᵥ (R *ᵥ a) = (a ⬝ᵥ R *ᵥ a) • a := by
    ext i
    rw [vecMulVec_mulVec, Pi.smul_apply, Pi.smul_apply, op_smul_eq_mul, smul_eq_mul, mul_comm]
  rw [star_trivial, add_mulVec, mulVec_mulVec, nonsing_inv_mul _ (det_unit hR),
    one_mulVec, smul_mulVec, hv, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (R *ᵥ a) a, smul_eq_mul, smul_eq_mul] at ht
  apply pos_of_mul_pos_left _ hq.le
  linarith

theorem rank_one_inverse (hR : R.PosDef) (a : Fin n → ℝ)
    (hp : (R⁻¹ + s • vecMulVec a a).PosDef) :
    (R⁻¹ + s • vecMulVec a a)⁻¹ =
      R - (s / (1 + s * (a ⬝ᵥ R *ᵥ a))) • (R * vecMulVec a a * R) := by
  have hn := rank_one_denominator hR a hp
  have h : vecMulVec a a * (R * vecMulVec a a * R) =
      (a ⬝ᵥ R *ᵥ a) • (vecMulVec a a * R) := by
    rw [← Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec,
      vecMulVec_smul, Matrix.smul_mul]
  apply inv_eq_right_inv
  rw [mul_sub, add_mul, nonsing_inv_mul _ (det_unit hR), Matrix.smul_mul,
    Matrix.mul_smul, add_mul, Matrix.smul_mul, h,
    ← Matrix.mul_assoc R⁻¹, ← Matrix.mul_assoc R⁻¹, nonsing_inv_mul _ (det_unit hR),
    one_mul, smul_smul, show vecMulVec a a * R + (s * (a ⬝ᵥ R *ᵥ a)) • (vecMulVec a a * R) =
      (1 + s * (a ⬝ᵥ R *ᵥ a)) • (vecMulVec a a * R) by rw [add_smul, one_smul], smul_smul, div_mul_cancel₀ _ hn.ne', add_sub_cancel_right]

theorem rank_one_trace (hR : R.PosDef) (a : Fin n → ℝ)
    (hp : (R⁻¹ + s • vecMulVec a a).PosDef) :
    ((R⁻¹ + s • vecMulVec a a)⁻¹).trace = R.trace -
      s * (a ⬝ᵥ (R ^ 2) *ᵥ a) / (1 + s * (a ⬝ᵥ R *ᵥ a)) := by
  rw [rank_one_inverse hR a hp, trace_sub, trace_smul, trace_mul_cycle,
    mul_vecMulVec, trace_vecMulVec, dotProduct_comm _ a, pow_two, smul_eq_mul]
  ring

open scoped MatrixOrder in
theorem trace_psd_product (hR : R.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (R * B).trace := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  rw [Matrix.mul_assoc, trace_mul_comm]
  exact (hB.mul_mul_conjTranspose_same A).trace_nonneg

theorem fro_sq_mono (hR : R.PosDef) (hB : B.PosDef) (h : (R - B).PosSemidef) :
    fro B ^ 2 ≤ fro R ^ 2 := by
  rw [← trace_sq_eq_fro_sq hB.isHermitian, ← trace_sq_eq_fro_sq hR.isHermitian,
    pow_two, pow_two]
  have h₁ := trace_psd_product h hB.posSemidef
  have h₂ := trace_psd_product hR.posSemidef h
  rw [sub_mul, trace_sub] at h₁
  rw [mul_sub, trace_sub] at h₂
  exact (sub_nonneg.mp h₁).trans (sub_nonneg.mp h₂)

end SubGaussian.Manuscript
