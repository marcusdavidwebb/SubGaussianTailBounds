import SingularValueBounds.Manuscript.Correction

/-! # Spectral estimates for §3.2

In a common orthonormal basis both resolvents and their squares decrease
with the displacement. The same scalar calculation gives the two trace bounds.
-/

open Matrix Filter Topology Unitary

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ}

variable {R B : (SqMat n)} {s t c ε : ℝ}

theorem diag_entry_le {Q : unitary (SqMat n)} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (hb : fro (basisDiag Q d) ^ 2 ≤ c ^ 2) (hc : 0 ≤ c) (i : Fin n) : d i ≤ c := by
  rw [basisDiag_fro_sq Q hd] at hb
  have h := (Finset.single_le_sum (f := fun j => d j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)).trans hb
  nlinarith

theorem resolvent_square_order (hR : R.PosDef) (hs : 0 ≤ s) (ht : s ≤ t) :
    (resolvent R s - resolvent R t).PosSemidef ∧
    (resolvent R s ^ 2 - resolvent R t ^ 2).PosSemidef := by
  rw [basisDiag_spectral hR.isHermitian, resolvent_basisDiag _ hR.eigenvalues_pos hs,
    resolvent_basisDiag _ hR.eigenvalues_pos (hs.trans ht), basisDiag_sq, basisDiag_sq]
  have hp (i : Fin n) := add_pos_of_pos_of_nonneg (inv_pos.mpr (hR.eigenvalues_pos i)) hs
  have hle (i : Fin n) := inv_anti₀ (hp i) (add_le_add_right ht _)
  exact ⟨basisDiag_sub_psd hle, basisDiag_sub_psd fun i =>
    pow_le_pow_left₀ (inv_pos.mpr (add_pos_of_pos_of_nonneg
      (inv_pos.mpr (hR.eigenvalues_pos i)) (hs.trans ht))).le (hle i) 2⟩

theorem row_quad_mono (h : (R - B).PosSemidef) (a : Fin n → ℝ) :
    a ⬝ᵥ B *ᵥ a ≤ a ⬝ᵥ R *ᵥ a := by
  simpa [star_trivial, sub_mulVec, dotProduct_sub] using h.dotProduct_mulVec_nonneg a

theorem V_antitone (hR : R.PosDef) (a : Fin n → ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    V R t a ≤ V R s a := by
  obtain ⟨h₁, h₂⟩ := resolvent_square_order hR hs ht
  open scoped Matrix.Norms.Frobenius in
    exact add_le_add (row_quad_mono h₁ a)
      (div_le_div_of_nonneg_right (row_quad_mono h₂ a) (norm_nonneg R))

theorem trace_product_lower (hR : R.PosDef) (hs : 0 ≤ s) :
    fro R ^ 2 ≤ (1 + s * fro R) * (R * resolvent R s).trace := by
  rw [basisDiag_spectral hR.isHermitian, resolvent_basisDiag _ hR.eigenvalues_pos hs,
    basisDiag_mul, basisDiag_trace, basisDiag_fro_sq _ hR.eigenvalues_pos, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := hR.eigenvalues_pos i
  have hle := diag_entry_le (Q := hR.isHermitian.eigenvectorUnitary)
    hR.eigenvalues_pos le_rfl (by open scoped Matrix.Norms.Frobenius in exact norm_nonneg _) i
  have ht := add_pos_of_pos_of_nonneg (inv_pos.mpr hp) hs
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ ht]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hle hs]

theorem trace_product_upper (hR : R.PosDef) (hs : 0 ≤ s)
    (hp : (R⁻¹ + (-s) • (1 : SqMat n)).PosDef)
    (hb : fro R ^ 2 ≤ c ^ 2) (hc : 0 ≤ c) :
    (1 - s * c) * (R * resolvent R (-s)).trace ≤ fro R ^ 2 := by
  rw [basisDiag_spectral hR.isHermitian] at hp hb ⊢
  rw [basisDiag_inv hR.eigenvalues_pos, basisDiag_add_scalar, basisDiag_posDef] at hp
  rw [resolvent, basisDiag_inv hR.eigenvalues_pos, basisDiag_add_scalar, basisDiag_inv hp,
    basisDiag_mul, basisDiag_trace, basisDiag_fro_sq _ hR.eigenvalues_pos, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hR.eigenvalues_pos i
  have hle := diag_entry_le hR.eigenvalues_pos hb hc i
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (hp i)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hle hs]

end SubGaussian.Manuscript
