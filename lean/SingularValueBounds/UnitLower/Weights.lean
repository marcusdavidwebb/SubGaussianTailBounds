import SingularValueBounds.UnitLower.Spectrum

/-! # Spectral weights in the denominator and in its correction -/

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL Matrix Finset
open scoped Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p β : ι → ℝ}
  {O : Matrix.unitaryGroup ι ℝ} {b : ℝ}

def numerator (p : ι → ℝ) := diagonal (fun i => p i ^ 2)

def mainWeight (p : ι → ℝ) (b : ℝ) :=
  compressionMatrix p p + b • vecMulVec p p

def remainder (p : ι → ℝ) (b : ℝ) :=
  compressionMatrix p p - b⁻¹ • (compressionMatrix p p)^2

def excess (p : ι → ℝ) (b : ℝ) := mainWeight p b - remainder p b

omit [Fintype ι] in
theorem numerator_psd (p : ι → ℝ) : (numerator p).PosSemidef :=
  PosSemidef.diagonal fun i => sq_nonneg (p i)

theorem numerator_sq (p : ι → ℝ) : trace (numerator p ^ 2) = ∑ i, p i^4 := by
  simp only [numerator, diagonal_pow, trace_diagonal, Pi.pow_apply, ← pow_mul]

namespace Compression

theorem main_psd (h : Compression p β O b) : (mainWeight p b).PosSemidef :=
  (compressionMatrix_nonneg h.pos p).add ((outer_posSemidef p).smul h.b_nonneg)

theorem main_trace (h : Compression p β O b) :
    trace (mainWeight p b) = (∑ i, p i) - (∑ i, p i^3) + b := by
  rw [mainWeight, trace_add, trace_smul, trace_vecMulVec, h.toNormalized.compression_trace]
  simp [smul_eq_mul, dotProduct, h.toNormalized.sum_one]

theorem main_diag (p : ι → ℝ) (b : ℝ) (i : ι) :
    mainWeight p b i i = p i - 2*p i^3 + ((∑ j, p j^3)+b)*p i^2 := by
  rw [mainWeight, Matrix.add_apply, Normalized.compression_diag, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  ring

theorem numerator_trace_mul (h : Compression p β O b) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x^2 = ∑ i, p i^4) :
    trace (numerator p * mainWeight p b) ≤
      (∑ i, p i^3) - 2*x^3 + ((∑ j, p j^3)+b)*x^2 := by
  have he (i : ι) : (numerator p * mainWeight p b) i i =
      p i^3 - 2*p i^5 + ((∑ j, p j^3)+b)*p i^4 := by
    rw [numerator, diagonal_mul, main_diag]; ring
  simp only [Matrix.trace, Matrix.diag, he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hx']
  linarith only [h.toNormalized.fifth_lower hx hx']

private theorem off (h : Compression p β O b) :
    compressionMatrix p p * vecMulVec p p = 0 := by
  rw [Matrix.mul_vecMulVec, compressionMatrix, ← Matrix.mulVec_mulVec,
    compressionProjection_mulVec h.toNormalized.sum_one, mulVec_zero, zero_vecMulVec]

theorem main_sq (h : Compression p β O b) :
    trace (mainWeight p b ^ 2) = (∑ i, β i^2)+b^2 := by
  let T := compressionMatrix p p
  let V := vecMulVec p p
  have h₁ : trace (T^2) = ∑ i, β i^2 := h.toNormalized.compression_sq.trans h.squared.symm
  have h₂ : trace (V^2) = 1 := by
    rw [show V = vecMulVec p p from rfl, sq, outer_mul_outer, h.toNormalized.sum_one,
      one_smul, trace_vecMulVec]
    exact h.toNormalized.sum_one
  change trace ((T + b • V)^2) = _
  rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_add, trace_add, trace_smul,
    trace_smul, trace_smul, trace_smul, ← sq, ← sq, h₁, h₂, trace_mul_comm V T,
    show T * V = 0 from h.off, trace_zero]
  simp [sq]

theorem remainder_spec (h : Compression p β O b) :
    remainder p b = O.val * diagonal (fun i => β i - b⁻¹ * (β i)^2) * star O.val := by
  rw [remainder, h.spec, sq, unitary_conjugate_mul, diagonal_mul_diagonal,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases hij : i=j <;> simp [diagonal, hij, sq]

theorem remainder_range (h : Compression p β O b) (i : ι) :
    0 ≤ β i - b⁻¹ * β i^2 ∧ β i - b⁻¹ * β i^2 ≤ β i := by
  have hb := h.b_nonneg
  have hi := h.nonneg i
  refine ⟨?_, sub_le_self _ (by positivity)⟩
  rcases hb.eq_or_lt with he | hb
  · simpa [← he] using hi
  rw [sub_nonneg, inv_mul_le_iff₀ hb]
  nlinarith [h.le i]

theorem remainder_psd (h : Compression p β O b) : (remainder p b).PosSemidef := by
  rw [h.remainder_spec]
  exact (PosSemidef.diagonal (fun i => (h.remainder_range i).1)).mul_mul_conjTranspose_same _

theorem excess_psd (h : Compression p β O b) : (excess p b).PosSemidef := by
  rw [excess, mainWeight, remainder, add_sub_sub_cancel]
  exact ((outer_posSemidef p).smul h.b_nonneg).add
    (((compressionMatrix_nonneg h.pos p).pow 2).smul (inv_nonneg.mpr h.b_nonneg))

theorem remainder_trace (h : Compression p β O b) :
    b * trace (remainder p b) = b*((∑ i, p i)-(∑ i, p i^3)) - ∑ i, β i^2 := by
  rw [remainder, trace_sub, h.toNormalized.compression_trace, trace_smul,
    h.toNormalized.compression_sq, ← h.squared, smul_eq_mul, mul_sub]
  rcases h.b_nonneg.eq_or_lt with he | hb
  · have hz (i : ι) : β i = 0 := le_antisymm ((h.le i).trans_eq he.symm) (h.nonneg i)
    simp [hz]
  rw [mul_inv_cancel_left₀ hb.ne']

theorem remainder_sq (h : Compression p β O b) :
    trace (remainder p b ^ 2) ≤ trace (mainWeight p b * remainder p b) ∧
      trace (mainWeight p b * remainder p b) ≤ (∑ i, β i^2)-b^2 := by
  have hoff : remainder p b * vecMulVec p p = 0 := by
    rw [remainder, Matrix.sub_mul, Matrix.smul_mul, sq, Matrix.mul_assoc, h.off,
      Matrix.mul_zero, smul_zero, sub_zero]
  have he : trace (mainWeight p b * remainder p b) =
      trace (compressionMatrix p p * remainder p b) := by
    rw [mainWeight, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul,
      trace_mul_comm (vecMulVec _ _), hoff, trace_zero, smul_zero, add_zero]
  rw [he, h.remainder_spec, h.spec, sq, unitary_conjugate_mul, unitary_conjugate_mul,
    unitary_conjugate_trace, unitary_conjugate_trace, diagonal_mul_diagonal,
    diagonal_mul_diagonal, trace_diagonal, trace_diagonal]
  constructor
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.remainder_range i).2
      (h.remainder_range i).1
  obtain ⟨k, hk⟩ := h.attains
  have hzero : β k - b⁻¹ * β k^2 = 0 := by
    rw [hk]
    by_cases hb : b = 0
    · simp [hb]
    field_simp
    ring
  rw [← add_sum_erase _ _ (mem_univ k), hzero, mul_zero, zero_add, ← hk,
    ← sum_erase_eq_sub (mem_univ k)]
  refine sum_le_sum fun i _ => ?_
  rw [hk]
  exact (mul_le_mul_of_nonneg_left (h.remainder_range i).2 (h.nonneg i)).trans_eq (sq _).symm

theorem excess_sq (h : Compression p β O b) :
    trace (excess p b ^ 2) + trace (remainder p b ^ 2) ≤ (∑ i, β i^2)+b^2 := by
  rw [excess, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub, trace_mul_comm (remainder p b) (mainWeight p b), ← sq, ← sq, h.main_sq]
  linarith only [h.remainder_sq.1]

end Compression
end
end SubGaussian.UnitLower
