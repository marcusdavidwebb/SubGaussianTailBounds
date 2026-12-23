import SingularValueBounds.Main.Statement
import SingularValueBounds.KL.Weighted.Gaussian
import SingularValueBounds.KL.Certificates.Enclosures
import SingularValueBounds.KL.Barrier.Roots

/-! # Internal matrix quantities and barrier bounds

The Frobenius and spectral norms here are the Euclidean matrix norms.
The public coefficients are independent of the choice of barrier.
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators

namespace SingularValueBounds.KL
noncomputable section

section MatrixQuantities
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit Euclidean Frobenius norm, not the default `Matrix` norm. -/
def frobenius (R : Matrix ι ι ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, R i j ^ 2)

omit [DecidableEq ι] in
theorem frobenius_nonneg (R : Matrix ι ι ℝ) : 0 ≤ frobenius R := Real.sqrt_nonneg _

omit [DecidableEq ι] in
theorem frobenius_sq (R : Matrix ι ι ℝ) :
    frobenius R ^ 2 = ∑ i, ∑ j, R i j ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem trace_square_eq_sum_sq {R : Matrix ι ι ℝ} (hR : R.IsHermitian) :
    Matrix.trace (R ^ 2) = ∑ i, ∑ j, R i j ^ 2 := by
  have hs : Rᵀ = R := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.eq
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hji : R j i = R i j := congrFun (congrFun hs i) j
  rw [hji]

theorem frobenius_eq_sqrt_trace_square {R : Matrix ι ι ℝ} (hR : R.IsHermitian) :
    frobenius R = Real.sqrt (Matrix.trace (R ^ 2)) := by
  rw [trace_square_eq_sum_sq hR]
  rfl

theorem frobenius_pos [Nonempty ι] {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    0 < frobenius R := by
  rw [frobenius_eq_sqrt_trace_square hR.isHermitian]
  exact Real.sqrt_pos.2 (trace_square_pos hR)

/-- The Euclidean operator norm of a PSD matrix in spectral form. -/
def spectralMaximum [Nonempty ι] (R : Matrix ι ι ℝ) (hR : R.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hR.eigenvalues

theorem eigenvalue_le_spectralMaximum [Nonempty ι] {R : Matrix ι ι ℝ}
    (hR : R.IsHermitian) (i : ι) : hR.eigenvalues i ≤ spectralMaximum R hR :=
  Finset.le_sup' _ (Finset.mem_univ i)

theorem spectralMaximum_le_frobenius [Nonempty ι] {R : Matrix ι ι ℝ}
    (hR : R.PosSemidef) : spectralMaximum R hR.isHermitian ≤ frobenius R := by
  apply Finset.sup'_le
  intro i _
  have hi : hR.isHermitian.eigenvalues i ^ 2 ≤ Matrix.trace (R ^ 2) := by
    rw [real_spectral_trace_square hR.isHermitian]
    exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hf := frobenius_sq R
  rw [← trace_square_eq_sum_sq hR.isHermitian] at hf
  nlinarith [frobenius_nonneg R, hR.eigenvalues_nonneg i]

def spectralRatio [Nonempty ι] (R : Matrix ι ι ℝ) (hR : R.PosDef) : ℝ :=
  spectralMaximum R hR.isHermitian / frobenius R

theorem spectralRatio_pos_le_one [Nonempty ι] {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    0 < spectralRatio R hR ∧ spectralRatio R hR ≤ 1 := by
  have hf := frobenius_pos hR
  have hm : 0 < spectralMaximum R hR.isHermitian :=
    (hR.eigenvalues_pos (Classical.arbitrary ι)).trans_le
      (eigenvalue_le_spectralMaximum hR.isHermitian _)
  exact ⟨div_pos hm hf, (div_le_one hf).2 (spectralMaximum_le_frobenius hR.posSemidef)⟩

/-- A constant upper bound on a trace-dependent cost. -/
def regularityCost (K w : ℝ) (R : Matrix ι ι ℝ) : ℝ :=
  K ^ 2 * Matrix.trace R + w * frobenius R

end MatrixQuantities
end
end SingularValueBounds.KL
