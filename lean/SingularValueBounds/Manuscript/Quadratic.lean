import SingularValueBounds.Manuscript.Gaussian
import SingularValueBounds.Manuscript.Projection

/-! # Lemma 3.2, the general quadratic MGF

In Hsu, Kakade and Zhang (2012), Remark 2.3, take mean zero and
Σ = B. Diagonalising B directly also covers the zero matrix and every
singular positive semidefinite B. Isotropy is not used.
-/

open MeasureTheory ProbabilityTheory Matrix NLAlib Real
open scoped NNReal

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a : Ω → Fin n → ℝ} {K t : ℝ} {B : SqMat n}

private theorem orthogonal_cols (Q : unitary (SqMat n)) :
    HasOrthonormalCols (Q : SqMat n) :=
  hasOrthonormalCols_iff_mem_unitaryGroup.mpr Q.2

/-- The Euclidean operator norm becomes the maximum absolute diagonal entry. -/
theorem basisDiag_specNorm (Q : unitary (SqMat n)) (d : Fin n → ℝ) :
    specNorm (basisDiag Q d) = ‖d‖ := by
  have hQ := orthogonal_cols Q
  rw [basisDiag, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    hQ.specNorm_mul_conjTranspose_right, hQ.specNorm_mul_left, specNorm_diagonal]

/-- Squared Frobenius norm for a possibly singular real symmetric matrix. -/
theorem basisDiag_fro_sq_all (Q : unitary (SqMat n)) (d : Fin n → ℝ) :
    fro (basisDiag Q d) ^ 2 = ∑ i, d i ^ 2 := by
  have hQ := orthogonal_cols Q
  rw [fro_eq_frobNorm, basisDiag, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    hQ.frobNorm_mul_conjTranspose_right, hQ.frobNorm_mul_left, frobNorm_diagonal_sq]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem rotated_proxy {c : ℝ≥0} (ha : IsSubgaussianVector a c μ)
    (Q : unitary (SqMat n)) :
    IsSubgaussianVector (fun ω => (Q : SqMat n)ᴴ *ᵥ a ω) c μ := by
  apply (ha.mulVec _).mono
  refine mul_le_of_le_one_right' (pow_le_one₀ bot_le ?_)
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (specNorm_nonneg _),
    specNorm_conjTranspose]
  exact (orthogonal_cols Q).specNorm_le_one

variable [IsProbabilityMeasure μ]

private theorem quadratic_mgf_in_basis
    (ha : IsSubgaussianVector a ⟨K ^ 2, sq_nonneg K⟩ μ)
    (Q : unitary (SqMat n)) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ht : 0 ≤ t) (hsmall : 2 * t * K ^ 2 * specNorm (basisDiag Q d) < 1) :
    Integrable (fun ω => exp (t * (a ω ⬝ᵥ (basisDiag Q d *ᵥ a ω)))) μ ∧
    (∫ ω, exp (t * (a ω ⬝ᵥ (basisDiag Q d *ᵥ a ω))) ∂μ) ≤
      exp (t * K ^ 2 * (basisDiag Q d).trace +
        t ^ 2 * K ^ 4 * fro (basisDiag Q d) ^ 2 /
          (1 - 2 * t * K ^ 2 * specNorm (basisDiag Q d))) := by
  rw [basisDiag_specNorm] at hsmall
  have hxy (i) : 2 * (K ^ 2 * (t * d i)) ≤ 2 * t * K ^ 2 * ‖d‖ := by
    calc
      _ = 2 * t * K ^ 2 * d i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i)) (by positivity)
  have h := diagonal_mgf (rotated_proxy ha Q) (w := fun i => t * d i)
    (fun i => mul_nonneg ht (hd i)) hxy hsmall
  simp_rw [basisDiag_quadForm, Finset.mul_sum _ _ t, ← mul_assoc t]
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [basisDiag_trace, basisDiag_fro_sq_all, basisDiag_specNorm]
  congr 1
  change ∑ i, (K ^ 2 * (t * d i) + (K ^ 2 * (t * d i)) ^ 2 /
    (1 - 2 * t * K ^ 2 * ‖d‖)) = _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Lemma 3.2 (quadratic-mgf). The proxy uses K², so the estimate
also holds for K = 0. The domain is the strict product inequality. -/
theorem quadratic_mgf (ha : IsSubgaussianVector a ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hB : B.PosSemidef) (ht : 0 ≤ t) (hsmall : 2 * t * K ^ 2 * specNorm B < 1) :
    Integrable (fun ω => exp (t * (a ω ⬝ᵥ (B *ᵥ a ω)))) μ ∧
    log (∫ ω, exp (t * (a ω ⬝ᵥ (B *ᵥ a ω))) ∂μ) ≤
      t * K ^ 2 * B.trace + t ^ 2 * K ^ 4 * fro B ^ 2 / (1 - 2 * t * K ^ 2 * specNorm B) := by
  have hs := basisDiag_spectral hB.isHermitian
  rw [hs] at hsmall ⊢
  obtain ⟨hi,hb⟩ := quadratic_mgf_in_basis ha _ _ hB.eigenvalues_nonneg ht hsmall
  exact ⟨hi, (Real.log_le_iff_le_exp (mgf_pos hi)).mpr hb⟩

end SubGaussian.Manuscript
