import SingularValueBounds.Manuscript.Basic

/-! # Resolvents in a fixed orthonormal basis

The spectral calculations in §§2–3 are pointwise. No eigenbasis is chosen
as a function of the random rows in any measurability argument.
-/

open Matrix Filter Topology Unitary

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ}
abbrev SqMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {R B : (SqMat n)} {s t c ε : ℝ}

theorem det_unit (hR : R.PosDef) : IsUnit R.det :=
  (isUnit_iff_isUnit_det R).mp hR.isUnit

theorem pd_inv_inv (hR : R.PosDef) : R⁻¹⁻¹ = R :=
  inv_eq_right_inv (nonsing_inv_mul _ (det_unit hR))

theorem add_scalar_posDef (hR : R.PosDef) (hs : 0 ≤ s) : (R + s • (1 : (SqMat n))).PosDef :=
  hR.add_posSemidef (PosSemidef.one.smul hs)

theorem resolvent_posDef (hR : R.PosDef) (hs : 0 ≤ s) : (resolvent R s).PosDef :=
  (add_scalar_posDef hR.inv hs).inv

theorem resolvent_inv (hR : R.PosDef) (hs : 0 ≤ s) :
    (resolvent R s)⁻¹ = R⁻¹ + s • (1 : (SqMat n)) :=
  pd_inv_inv (add_scalar_posDef hR.inv hs)

theorem resolvent_zero (hR : R.PosDef) : resolvent R 0 = R := by
  rw [resolvent, zero_smul, add_zero, pd_inv_inv hR]

/-- A diagonal matrix viewed in a specified orthonormal basis. -/
def basisDiag (Q : unitary (SqMat n)) (d : Fin n → ℝ) : (SqMat n) :=
  conjStarAlgAut ℝ _ Q (diagonal d)

variable {Q : unitary (SqMat n)} {d e : Fin n → ℝ}

theorem basisDiag_spectral (hB : B.IsHermitian) :
    B = basisDiag hB.eigenvectorUnitary hB.eigenvalues := by
  exact hB.spectral_theorem

theorem basisDiag_posDef : (basisDiag Q d).PosDef ↔ ∀ i, 0 < d i := by
  rw [basisDiag, conjStarAlgAut_apply, Matrix.IsUnit.posDef_star_right_conjugate_iff
    (isUnit_coe (U := Q)), posDef_diagonal_iff]

theorem basisDiag_sub_psd (h : ∀ i, e i ≤ d i) :
    (basisDiag Q d - basisDiag Q e).PosSemidef := by
  unfold basisDiag
  rw [← map_sub, conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff (isUnit_coe (U := Q)), diagonal_sub,
    posSemidef_diagonal_iff]
  exact fun i => sub_nonneg.mpr (h i)

theorem basisDiag_add_scalar (Q : unitary (SqMat n)) (d : Fin n → ℝ) (s : ℝ) :
    basisDiag Q d + s • (1 : (SqMat n)) = basisDiag Q (fun i => d i + s) := by
  have ha : diagonal (fun i => d i + s) = diagonal d + s • (1 : (SqMat n)) := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_add]
    simp
  unfold basisDiag
  rw [ha, map_add, map_smul, map_one]

theorem basisDiag_mul (Q : unitary (SqMat n)) (d e : Fin n → ℝ) :
    basisDiag Q d * basisDiag Q e = basisDiag Q (fun i => d i * e i) := by
  unfold basisDiag
  rw [← map_mul, diagonal_mul_diagonal]

theorem basisDiag_sq (Q : unitary (SqMat n)) (d : Fin n → ℝ) :
    basisDiag Q d ^ 2 = basisDiag Q (fun i => d i ^ 2) := by
  simp only [pow_two, basisDiag_mul]

theorem basisDiag_inv (hd : ∀ i, 0 < d i) (Q : unitary (SqMat n)) :
    (basisDiag Q d)⁻¹ = basisDiag Q (fun i => (d i)⁻¹) := by
  apply inv_eq_right_inv
  rw [basisDiag_mul, show (fun i => d i * (d i)⁻¹) = (fun _ => 1) from
    funext fun i => mul_inv_cancel₀ (hd i).ne', basisDiag, diagonal_one, map_one]

theorem basisDiag_trace (Q : unitary (SqMat n)) (d : Fin n → ℝ) :
    (basisDiag Q d).trace = ∑ i, d i := by
  rw [basisDiag, conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]
  simp [trace]

theorem basisDiag_fro_sq (Q : unitary (SqMat n)) (hd : ∀ i, 0 < d i) :
    fro (basisDiag Q d) ^ 2 = ∑ i, d i ^ 2 := by
  rw [← trace_sq_eq_fro_sq (basisDiag_posDef.mpr hd).isHermitian, basisDiag_sq,
    basisDiag_trace]

theorem resolvent_basisDiag (Q : unitary (SqMat n)) (hd : ∀ i, 0 < d i) (hs : 0 ≤ s) :
    resolvent (basisDiag Q d) s = basisDiag Q (fun i => ((d i)⁻¹ + s)⁻¹) := by
  rw [resolvent, basisDiag_inv hd, basisDiag_add_scalar,
    basisDiag_inv (fun i => add_pos_of_pos_of_nonneg (inv_pos.mpr (hd i)) hs)]

end SubGaussian.Manuscript
