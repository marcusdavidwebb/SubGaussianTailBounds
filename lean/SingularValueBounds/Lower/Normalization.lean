import SingularValueBounds.Lower.Spectrum
import SingularValueBounds.KL.Lower.Comparison

/-! # Normalisation of the compression by the Frobenius norm -/

open Matrix Finset
open scoped Matrix
namespace SingularValueBounds.KL
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def normalizedSpectrum {R : Matrix ι ι ℝ} (hR : R.PosDef) (i : ι) :=
  hR.isHermitian.eigenvalues i / frobenius R

lemma normalizedSpectrum_pos {R : Matrix ι ι ℝ} (hR : R.PosDef) (i : ι) :
    0 < normalizedSpectrum hR i :=
  div_pos (hR.eigenvalues_pos i) (frobenius_pos hR)

lemma normalizedSpectrum_scale {R : Matrix ι ι ℝ} (hR : R.PosDef) (i : ι) :
    hR.isHermitian.eigenvalues i = frobenius R * normalizedSpectrum hR i :=
  (mul_div_cancel₀ _ (frobenius_pos hR).ne').symm

lemma normalizedSpectrum_sq {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    ∑ i, normalizedSpectrum hR i ^ 2 = 1 := by
  have hf := frobenius_sq R
  rw [← trace_square_eq_sum_sq hR.isHermitian, real_spectral_trace_square hR.isHermitian] at hf
  simp only [normalizedSpectrum, div_pow, ← sum_div, ← hf,
    div_self (pow_ne_zero 2 (frobenius_pos hR).ne')]

omit [Nonempty ι] in
lemma normalizedSpectrum_sum {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    ∑ i, normalizedSpectrum hR i = R.trace / frobenius R := by
  simp only [normalizedSpectrum, ← sum_div, real_spectral_trace hR.isHermitian]

omit [Nonempty ι] in
lemma normalizedSpectrum_quadratic {R : Matrix ι ι ℝ} (hR : R.PosDef) (a : ι → ℝ) :
    a ⬝ᵥ (lowerWeight R *ᵥ a) = ∑ i, normalizedSpectrum hR i ^ 2 *
      (star (hR.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ a) i ^ 2 := by
  have hf := frobenius_sq R
  rw [← trace_square_eq_sum_sq hR.isHermitian] at hf
  rw [lowerWeight, ← hf, smul_mulVec, dotProduct_smul, smul_eq_mul,
    real_spectral_square hR.isHermitian, quadratic_conjugate_diagonal, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [normalizedSpectrum, div_pow, div_eq_mul_inv]
  ring

omit [Nonempty ι] in
lemma normalized_compression_spectrum {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    ∃ (O : Matrix.unitaryGroup ι ℝ) (β : ι → ℝ), (∀ i, 0 ≤ β i) ∧
      compressionMatrix p p = O.val * diagonal β * star O.val := by
  have h := compressionMatrix_nonneg hp p
  exact ⟨h.isHermitian.eigenvectorUnitary, h.isHermitian.eigenvalues,
    h.eigenvalues_nonneg, real_spectral_decomposition h.isHermitian⟩

theorem normalized_lowerShift {R : Matrix ι ι ℝ} (hR : R.PosDef) (a : ι → ℝ)
    {p β : ι → ℝ} {F : ℝ} (hF : F ≠ 0)
    (hp : ∀ i, hR.isHermitian.eigenvalues i = F * p i) (hn : ∑ i, p i ^ 2 = 1)
    {O : Matrix.unitaryGroup ι ℝ}
    (ht : compressionMatrix p p = O.val * diagonal β * star O.val)
    (hδ : ∀ i, F * lowerShift R hR a * β i < 1) :
    let b := star (hR.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ a
    let ξ := F * lowerShift R hR a
    ∑ i, p i ^ 2 * b i ^ 2 = lowerShift R hR a + ξ *
      ∑ j, β j / (1 - ξ * β j) * ∑ i, (O.val i j)^2 * b i ^ 2 := by
  intro b ξ
  have hd (v : ι → ℝ) : diagonal (fun i => F * v i) = F • diagonal v := by
    ext i j
    by_cases h : i = j <;> simp [diagonal, h]
  have hc : compressionMatrix hR.isHermitian.eigenvalues p =
      O.val * diagonal (fun i => F * β i) * star O.val := by
    rw [show hR.isHermitian.eigenvalues = fun i => F * p i from funext hp,
      compressionMatrix, hd, Matrix.mul_smul, Matrix.smul_mul,
      ← compressionMatrix, ht, hd, Matrix.mul_smul, Matrix.smul_mul]
  have heq (i) : lowerShift R hR a * (F * β i) = ξ * β i := by dsimp [ξ]; ring
  have hh := lowerShift_compressed hR a hF hp (by simpa only [sq] using hn)
    hc (fun i => (heq i).trans_lt (hδ i))
  rw [hh]
  congr 1
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [heq]
  dsimp only [ξ, b]
  ring

end
end SingularValueBounds.KL
