import MainTheoremStatement
import Mathlib

/-! # Resolvent notation for §§2–3

The row is a function on the column index set, as in the statement.
The matrix norm in the potential is always the Frobenius norm.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ}

/-- Frobenius norm, with the choice of norm local to this definition. -/
def fro (R : Matrix (Fin n) (Fin n) ℝ) : ℝ := ‖R‖

theorem fro_eq_frobNorm (R : Matrix (Fin n) (Fin n) ℝ) : fro R = NLAlib.frobNorm R := by
  simp only [fro, Matrix.frobenius_norm_def, NLAlib.frobNorm, Real.sqrt_eq_rpow, Real.rpow_two]

theorem fro_pos [NeZero n] {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) : 0 < fro R :=
  norm_pos_iff.mpr hR.isUnit.ne_zero

theorem trace_sq_eq_fro_sq {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) :
    (R ^ 2).trace = fro R ^ 2 := by
  rw [fro_eq_frobNorm, NLAlib.frobNorm_sq_eq_re_trace, hR.eq, pow_two]
  rfl

/-- §2 potential with c = C₀ L. -/
def potential (c : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : ℝ := R.trace + c * fro R

/-- §3.2, shifting the inverse by a scalar. -/
def resolvent (R : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) := (R⁻¹ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹

/-- Normalised quadratic form in the opening of §3. -/
def U (R : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) : ℝ :=
  a ⬝ᵥ ((R ^ 2) *ᵥ a) / (fro R) ^ 2

/-- The comparison form of §3.2, including the unshifted case s = 0. -/
def V (R : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (a : Fin n → ℝ) : ℝ :=
  a ⬝ᵥ (resolvent R s *ᵥ a) + a ⬝ᵥ ((resolvent R s ^ 2) *ᵥ a) / fro R

end SubGaussian.Manuscript
