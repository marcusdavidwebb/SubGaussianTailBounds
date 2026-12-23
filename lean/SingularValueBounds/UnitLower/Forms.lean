import SingularValueBounds.KL.Lower.Covariance
import SingularValueBounds.Scalar.CauchySchwarz

/-!
# Diagonal observations of positive quadratic forms

We observe only the diagonal in the chosen basis. In the covariance
bound we keep the full trace product by projecting *after* forming
a nonnegative linear combination of the two coefficient matrices.
-/

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL MeasureTheory Matrix Finset
open scoped Matrix

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ}
  {A B : Matrix ι ι ℝ}

def project (A : Matrix ι ι ℝ) := diagonal A.diag

theorem project_trace (A : Matrix ι ι ℝ) : trace (project A) = trace A := by
  rw [project, trace_diagonal]; rfl

omit [Fintype ι] in
theorem project_psd (hA : A.PosSemidef) : (project A).PosSemidef :=
  PosSemidef.diagonal (fun _ => hA.diag_nonneg)

private theorem project_sq (hA : A.PosSemidef) : trace (project A ^ 2) ≤ trace (A^2) := by
  rw [trace_square_eq_sum_sq hA.isHermitian, project, diagonal_pow, trace_diagonal]
  exact sum_le_sum fun i _ => single_le_sum (f := fun j => A i j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)

lemma trace_frob (hA : A.PosSemidef) : trace (A^2) = frobenius A ^ 2 := by
  rw [trace_square_eq_sum_sq hA.isHermitian, frobenius_sq]

def form (X : Ω → ι → ℝ) (A : Matrix ι ι ℝ) (a : ℝ) (ω : Ω) : ℝ :=
  a + quadraticForm (project A) X ω

omit [MeasurableSpace Ω] in
theorem form_eq (X : Ω → ι → ℝ) (A : Matrix ι ι ℝ) (a : ℝ) (ω : Ω) :
    form X A a ω = a + ∑ i, A i i * X ω i ^ 2 := by
  simp only [form, project, quadraticForm, dotProduct, mulVec_diagonal, Matrix.diag,
    mul_left_comm, sq]

omit [MeasurableSpace Ω] in
lemma form_nonneg (X : Ω → ι → ℝ) (hA : A.PosSemidef) (a : ℝ) (ω : Ω) :
    a ≤ form X A a ω := le_add_of_nonneg_right (quadraticForm_nonneg (project_psd hA) X ω)

variable (hsg : SubGaussianMGF μ X 1) (hiso : CentredIsotropic μ X)

include hiso in
lemma form_mean (A : Matrix ι ι ℝ) (a : ℝ) :
    (∫ ω, form X A a ω ∂μ) = a + A.trace := by
  unfold form
  rw [integral_add (integrable_const _) (hiso.quadratic_integrable _), hiso.quadratic_mean,
    project_trace, integral_const, probReal_univ, smul_eq_mul, one_mul]

include hsg in
lemma form_mem (A : Matrix ι ι ℝ) (a : ℝ) : MemLp (form X A a) 2 μ :=
  (memLp_const a).add (hsg.quadratic_memLp_two (project A))

include hsg hiso

private lemma diag_covariance (hA : A.PosSemidef) (hB : B.PosSemidef) :
    quadraticCovariance μ X (project A) (project B) ≤
      frobenius A * frobenius B + trace (A*B) := by
  by_cases haz : frobenius A = 0
  · rw [(frobenius_eq_zero_iff A).mp haz]
    simp [project, quadraticCovariance, centeredQuadratic, quadraticForm, KL.frobenius]
  by_cases hbz : frobenius B = 0
  · rw [(frobenius_eq_zero_iff B).mp hbz]
    simp [project, quadraticCovariance, centeredQuadratic, quadraticForm, KL.frobenius]
  have ha : 0 < frobenius A := lt_of_le_of_ne (frobenius_nonneg A) (Ne.symm haz)
  have hb : 0 < frobenius B := lt_of_le_of_ne (frobenius_nonneg B) (Ne.symm hbz)
  let s := frobenius B
  let t := frobenius A
  have hC := (endpoint_psd_smul A hA hb.le).add (endpoint_psd_smul B hB ha.le)
  have he : project (s • A + t • B) = s • project A + t • project B := by
    ext i j
    by_cases hi : i=j <;> simp [project, hi]
  have hn := quadraticCovariance_self_nonneg (μ := μ) (X := X)
    (s • project A + (-t) • project B)
  have hu := (quadraticCovariance_self_le hsg hiso _ (project_psd hC)).trans
    (mul_le_mul_of_nonneg_left (project_sq hC) (by norm_num : (0 : ℝ) ≤ 2))
  change quadraticCovariance μ X (project (s • A + t • B)) (project (s • A + t • B)) ≤
    2 * trace ((s • A + t • B)^2) at hu
  rw [he, quadraticCovariance_add_smul hsg, trace_square_add_smul, trace_frob hA,
    trace_frob hB] at hu
  rw [quadraticCovariance_add_smul hsg] at hn
  apply le_of_mul_le_mul_left _ (mul_pos hb ha)
  unfold s t at hu hn
  linarith only [hu, hn]

theorem form_mixed_eq (A B : Matrix ι ι ℝ) (a b : ℝ) :
    (∫ ω, form X A a ω * form X B b ω ∂μ) =
      (a+A.trace)*(b+B.trace) + quadraticCovariance μ X (project A) (project B) := by
  have h₁ := (hiso.quadratic_integrable (project B)).const_mul a
  have h₂ := (hiso.quadratic_integrable (project A)).const_mul b
  have h₃ := (hsg.quadratic_memLp_two (project A)).integrable_mul
    (hsg.quadratic_memLp_two (project B))
  have he (ω : Ω) : form X A a ω * form X B b ω =
      (a*b + a*quadraticForm (project B) X ω) + b*quadraticForm (project A) X ω +
        quadraticForm (project A) X ω * quadraticForm (project B) X ω := by unfold form; ring
  simp_rw [he]
  rw [integral_add (f := fun ω => (a*b + a*quadraticForm (project B) X ω) +
      b*quadraticForm (project A) X ω) (g := fun ω => quadraticForm (project A) X ω *
        quadraticForm (project B) X ω) (((integrable_const _).add h₁).add h₂) h₃,
    integral_add (f := fun ω => a*b + a*quadraticForm (project B) X ω)
      ((integrable_const _).add h₁) h₂, integral_add (integrable_const _) h₁,
    integral_const, integral_const_mul, integral_const_mul, hiso.quadratic_mean, hiso.quadratic_mean,
    quadraticCovariance_eq_mixed hsg hiso, project_trace, project_trace,
    probReal_univ, smul_eq_mul]
  ring

theorem form_mixed (hA : A.PosSemidef) (hB : B.PosSemidef) (a b : ℝ) :
    (∫ ω, form X A a ω * form X B b ω ∂μ) ≤
      (a+A.trace)*(b+B.trace) + (frobenius A * frobenius B + (A*B).trace) := by
  rw [form_mixed_eq hsg hiso]
  exact add_le_add le_rfl (diag_covariance hsg hiso hA hB)

theorem form_variance (hA : A.PosSemidef) (a : ℝ) :
    (∫ ω, (form X A a ω - (a+A.trace))^2 ∂μ) ≤ 2 * (A^2).trace := by
  have h := (quadraticCovariance_self_le hsg hiso _ (project_psd hA)).trans
    (mul_le_mul_of_nonneg_left (project_sq hA) (by norm_num : (0 : ℝ) ≤ 2))
  simpa only [form, add_sub_add_left_eq_sub, quadraticCovariance, centeredQuadratic,
    project_trace, ← sq] using h

theorem form_second (hA : A.PosSemidef) (a : ℝ) :
    (∫ ω, form X A a ω ^ 2 ∂μ) ≤ (a+A.trace)^2 + 2*(A^2).trace := by
  have h := form_mixed hsg hiso hA hA a a
  rw [trace_frob hA]
  simp only [← sq, trace_frob hA] at h
  linarith

theorem form_mixed_sq (hA : A.PosSemidef) (hB : B.PosSemidef) (a b : ℝ) :
    ((∫ ω, form X A a ω * form X B b ω ∂μ) - (a+A.trace)*(b+B.trace))^2 ≤
      4*(A^2).trace*(B^2).trace := by
  rw [form_mixed_eq hsg hiso, add_sub_cancel_left]
  have h := integral_mul_sq_le (centeredQuadratic_memLp hsg (project A))
    (centeredQuadratic_memLp hsg (project B))
  refine h.trans ?_
  have hv (C : Matrix ι ι ℝ) (hC : C.PosSemidef) :
      (∫ ω, centeredQuadratic (project C) X ω ^ 2 ∂μ) ≤ 2*(C^2).trace := by
    simpa only [quadraticCovariance, ← sq] using
      (quadraticCovariance_self_le hsg hiso _ (project_psd hC)).trans
        (mul_le_mul_of_nonneg_left (project_sq hC) (by norm_num : (0 : ℝ) ≤ 2))
  rw [show 4*(A^2).trace*(B^2).trace = 2*(A^2).trace*(2*(B^2).trace) by ring]
  exact mul_le_mul (hv A hA) (hv B hB) (integral_nonneg fun _ => sq_nonneg _)
    (by rw [trace_frob hA]; positivity)

end
end SubGaussian.UnitLower
