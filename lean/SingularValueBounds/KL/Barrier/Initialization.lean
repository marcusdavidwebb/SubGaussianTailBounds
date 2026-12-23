import SingularValueBounds.KL.Barrier.Process
import SingularValueBounds.Main.SpectralBounds

/-! # Scalar initialization and final strict spectral gaps -/
open Set MeasureTheory
open scoped BigOperators Matrix
namespace SingularValueBounds.KL
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def scalarResolvent (u : ℝ) (hu : 0 < u) : PositiveResolvent ι :=
  ⟨Matrix.diagonal (fun _ => u⁻¹), Matrix.PosDef.diagonal (fun _ => inv_pos.mpr hu)⟩

omit [Nonempty ι] in
lemma scalarResolvent_inv (u : ℝ) (hu : 0 < u) :
    (scalarResolvent (ι := ι) u hu).1⁻¹ = u • (1 : Matrix ι ι ℝ) := by
  rw [scalarResolvent, positive_diagonal_inverse _ (fun _ => inv_pos.mpr hu)]
  simp only [inv_inv]
  ext i j
  by_cases hij : i=j <;> simp [Matrix.diagonal, hij]

omit [Nonempty ι] in
lemma scalarResolvent_trace (u : ℝ) (hu : 0 < u) :
    Matrix.trace (scalarResolvent (ι := ι) u hu).1 = Fintype.card ι / u := by
  simp [scalarResolvent, Matrix.trace_diagonal, div_eq_mul_inv]

omit [Nonempty ι] in
lemma scalarResolvent_frobenius (u : ℝ) (hu : 0 < u) :
    frobenius (scalarResolvent (ι := ι) u hu).1 = Real.sqrt (Fintype.card ι) / u := by
  rw [frobenius_eq_sqrt_trace_square (scalarResolvent u hu).2.isHermitian]
  change Real.sqrt (Matrix.trace ((Matrix.diagonal (fun _ : ι => u⁻¹))^2)) = _
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Pi.pow_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr hu)]
  rfl

/-- A generic deterministic cost budget yields the final strict upper gap. -/
theorem process_upper_gap (c : CorrectionRule ι) (u : ℝ) (hu : 0 < u)
    (x : ℕ → ι → ℝ) (m : ℕ) :
    (((c.process true (scalarResolvent u hu) x m).shifts+u+
      (c.process true (scalarResolvent u hu) x m).outward) • (1 : Matrix ι ι ℝ) -
      (c.process true (scalarResolvent u hu) x m).gram).PosDef := by
  have hp := (c.process true (scalarResolvent (ι := ι) u hu) x m).positive.inv
  rw [c.process_inverse] at hp
  simp only [if_true, scalarResolvent_inv] at hp
  convert! hp using 1 <;> simp only [add_smul] <;> abel

/-- A generic deterministic cost budget yields the final strict lower gap. -/
theorem process_lower_gap (c : CorrectionRule ι) (u : ℝ) (hu : 0 < u)
    (x : ℕ → ι → ℝ) (m : ℕ) :
    ((c.process false (scalarResolvent u hu) x m).gram-
      ((c.process false (scalarResolvent u hu) x m).shifts-u-
        (c.process false (scalarResolvent u hu) x m).outward) • (1 : Matrix ι ι ℝ)).PosDef := by
  have hp := (c.process false (scalarResolvent (ι := ι) u hu) x m).positive.inv
  rw [c.process_inverse] at hp
  simp only [Bool.false_eq_true, if_false, scalarResolvent_inv] at hp
  convert! hp using 1 <;> simp only [sub_smul] <;> abel

end
end SingularValueBounds.KL
