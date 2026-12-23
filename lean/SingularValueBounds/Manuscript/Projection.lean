import SingularValueBounds.Manuscript.Vector
import SingularValueBounds.Manuscript.Resolvent
import NLAlib.Probability.SubGaussianVector.Norm

/-! # Opening of §3. Squares of unit projections

The orthogonal change of coordinates is deterministic. There is no need for
independence of the coordinates, either before or after the change of basis.
-/

open Matrix MeasureTheory ProbabilityTheory NLAlib Real

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a : Ω → Fin n → ℝ} {R : Matrix (Fin n) (Fin n) ℝ} {K : ℝ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ

/-- Quadratic form in the chosen orthonormal basis. -/
theorem basisDiag_quadForm (Q : unitary M) (d v : Fin n → ℝ) :
    v ⬝ᵥ (basisDiag Q d *ᵥ v) = ∑ i, d i * ((Q : M)ᴴ *ᵥ v) i ^ 2 := by
  rw [basisDiag, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    ← conjTranspose_eq_transpose_of_trivial]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

/-- Positivity in (defU). -/
theorem U_nonneg (hR : R.PosDef) (v : Fin n → ℝ) : 0 ≤ U R v := by
  apply div_nonneg _ (sq_nonneg _)
  simpa only [star_trivial] using (hR.posSemidef.pow 2).dotProduct_mulVec_nonneg v

/-- Isotropy gives the exact first moment of U. -/
theorem U_mean [NeZero n] (hR : R.PosDef) (hi : IsIsotropic a μ) :
    Integrable (fun ω => U R (a ω)) μ ∧ (∫ ω, U R (a ω) ∂μ) = 1 := by
  have hf := fro_pos hR
  constructor
  · simpa only [U, quadForm, star_trivial] using (hi.integrable_quadForm (R ^ 2)).div_const (fro R ^ 2)
  · have h := hi.integral_quadForm (R ^ 2)
    simp only [quadForm, star_trivial, trace_sq_eq_fro_sq hR.isHermitian] at h
    unfold U
    rw [integral_div, h, div_self (pow_ne_zero _ hf.ne')]

private theorem projection_square {X : Ω → ℝ} (hK : 0 < K)
    (h : HasSubgaussianMGF X ⟨K ^ 2, sq_nonneg K⟩ μ) :
    Integrable (fun ω => exp (1 / (4 * K ^ 2) * X ω ^ 2)) μ ∧
    (∫ ω, exp (1 / (4 * K ^ 2) * X ω ^ 2) ∂μ) ≤ √2 := by
  have he : 2 * (1 / (4 * K ^ 2)) * K ^ 2 = 1 / 2 := by field_simp; norm_num
  have hl : 2 * (1 / (4 * K ^ 2)) * K ^ 2 < 1 := by rw [he]; norm_num
  refine ⟨h.integrable_exp_mul_sq hl, (h.integral_exp_mul_sq_le (by positivity) hl).trans ?_⟩
  change 1 / √(1 - 2 * (1 / (4 * K ^ 2)) * K ^ 2) ≤ √2
  rw [he, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sqrt_div zero_le_one, sqrt_one,
    one_div, one_div, inv_inv]

/-- Jensen's inequality for exponential moments of a finite convex combination. -/
theorem convex_exp_integral {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {X : Fin n → Ω → ℝ} {b : ℝ}
    (hx : ∀ i, Integrable (fun ω => exp (X i ω)) μ ∧ (∫ ω, exp (X i ω) ∂μ) ≤ b) :
    Integrable (fun ω => exp (∑ i, w i * X i ω)) μ ∧
    (∫ ω, exp (∑ i, w i * X i ω) ∂μ) ≤ b := by
  have hm (i) : AEMeasurable (X i) μ := by
    simpa [Function.comp_def] using measurable_log.comp_aemeasurable
      (hx i).1.aestronglyMeasurable.aemeasurable
  have hi (i) (_ : i ∈ Finset.univ) := (hx i).1.const_mul (w i)
  have hsum := integrable_finsetSum Finset.univ hi
  have hle (ω) : exp (∑ i, w i * X i ω) ≤ ∑ i, w i * exp (X i ω) :=
    convexOn_exp.map_sum_le (p := fun i => X i ω) (fun i _ => hw i) h1 (fun _ _ => Set.mem_univ _)
  have hI : Integrable (fun ω => exp (∑ i, w i * X i ω)) μ := by
    refine hsum.mono_nonneg ?_ (ae_of_all _ fun _ => (exp_pos _).le) (ae_of_all _ hle)
    exact (measurable_exp.comp_aemeasurable (Finset.aemeasurable_fun_sum _ fun i _ =>
      (hm i).const_mul (w i))).aestronglyMeasurable
  refine ⟨hI, (integral_mono hI hsum hle).trans ?_⟩
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul]
  exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (hw i))).trans_eq
    (by rw [← Finset.sum_mul, h1, one_mul])

/-- U is a convex combination of squares of unit projections. -/
theorem U_projection [NeZero n] (hR : R.PosDef) :
    ∃ (w : Fin n → ℝ) (v : Fin n → Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, ‖WithLp.toLp 2 (v i)‖ = 1) ∧
      ∀ x, U R x = ∑ i, w i * (v i ⬝ᵥ x) ^ 2 := by
  let h := (hR.posSemidef.pow 2).isHermitian
  refine ⟨fun i => h.eigenvalues i / fro R ^ 2, fun i => ⇑(h.eigenvectorBasis i),
    fun i => div_nonneg ((hR.posSemidef.pow 2).eigenvalues_nonneg i) (sq_nonneg _),
    ?_, fun i => h.eigenvectorBasis.orthonormal.1 i, fun x => ?_⟩
  · rw [← Finset.sum_div]
    have ht : (R ^ 2).trace = ∑ i, h.eigenvalues i := h.trace_eq_sum_eigenvalues
    rw [← ht, trace_sq_eq_fro_sq hR.isHermitian, div_self (pow_ne_zero _ (fro_pos hR).ne')]
  · conv_lhs => rw [U, basisDiag_spectral h]
    rw [basisDiag_quadForm, Finset.sum_div,
      conjTranspose_eq_transpose_of_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec, h.eigenvectorUnitary_transpose_apply]
    ring

/-- The scale in §3, using the scalar square transform at 1/(4K²). -/
theorem U_scale [NeZero n] [IsProbabilityMeasure μ] (hR : R.PosDef) (hK : 0 < K)
    (ha : IsSubgaussianVector a ⟨K ^ 2, sq_nonneg K⟩ μ) :
    Integrable (fun ω => exp (U R (a ω) / (4 * K ^ 2))) μ ∧
    (∫ ω, exp (U R (a ω) / (4 * K ^ 2)) ∂μ) ≤ 2 := by
  obtain ⟨w,v,hw,h1,hv,hU⟩ := U_projection hR
  have hf (x) : U R x / (4 * K ^ 2) =
      ∑ i, w i * (1 / (4 * K ^ 2) * (v i ⬝ᵥ x) ^ 2) := by
    rw [hU, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hf]
  obtain ⟨hi, hb⟩ := convex_exp_integral hw h1
    (X := fun i ω => 1 / (4 * K ^ 2) * (v i ⬝ᵥ a ω) ^ 2)
    (fun i => projection_square hK (unit_projection_iff.mp ha _ (hv i)))
  exact ⟨hi, hb.trans (sqrt_le_iff.mpr (by norm_num))⟩

end SubGaussian.Manuscript
