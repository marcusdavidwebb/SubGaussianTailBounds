import SingularValueBounds.GeneralUpper.ShiftData

open MeasureTheory
open scoped BigOperators Matrix

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1400000

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def normalizedRow (V : Matrix.unitaryGroup ι ℝ) (X : Ω → ι → ℝ) (K : ℝ) :
    Ω → ι → ℝ := fun ω i => (star (V : Matrix ι ι ℝ) *ᵥ X ω) i / K

omit [Nonempty ι] [MeasurableSpace Ω] in
lemma normalizedRow_dot (V : Matrix.unitaryGroup ι ℝ) (X : Ω → ι → ℝ) (K : ℝ)
    (ω : Ω) (u : ι → ℝ) :
    u ⬝ᵥ normalizedRow V X K ω = (u ⬝ᵥ (star (V : Matrix ι ι ℝ) *ᵥ X ω))/K := by
  unfold dotProduct normalizedRow
  simp only [Finset.sum_div, mul_div_assoc]

omit [Nonempty ι] [IsProbabilityMeasure μ] in
lemma normalizedRow_measurable (V : Matrix.unitaryGroup ι ℝ) {X : Ω → ι → ℝ}
    (hiso : CentredIsotropic μ X) (K : ℝ) : Measurable (normalizedRow V X K) := by
  have h := (hiso.unitary V).measurable
  exact measurable_pi_lambda _ fun i => (measurable_pi_apply i |>.comp h).div_const K

omit [Nonempty ι] [IsProbabilityMeasure μ] in
lemma normalizedRow_subgaussian (V : Matrix.unitaryGroup ι ℝ) {X : Ω → ι → ℝ}
    {K : ℝ} (hK : 0 < K) (hsg : SubGaussianMGF μ X K) :
    SubGaussianMGF μ (normalizedRow V X K) 1 := by
  let Z := fun ω => star (V : Matrix ι ι ℝ) *ᵥ X ω
  have hz : SubGaussianMGF μ Z K := hsg.unitary V
  have he (u : ι → ℝ) (t : ℝ) (ω : Ω) :
      t*(u ⬝ᵥ normalizedRow V X K ω) = (t/K)*(u ⬝ᵥ Z ω) := by
    rw [normalizedRow_dot]
    unfold Z
    ring
  constructor
  · intro u t
    simp_rw [he]
    exact hz.integrable_exp u (t/K)
  · intro u t
    simp_rw [he]
    have h := hz.mgf_bound u (t/K)
    have hpow : (t/K)^2*K^2 = t^2 := by field_simp [hK.ne']
    rw [hpow] at h
    simpa only [one_pow, mul_one] using h

omit [Nonempty ι] [IsProbabilityMeasure μ] in
lemma normalizedRow_second (V : Matrix.unitaryGroup ι ℝ) {X : Ω → ι → ℝ}
    {K : ℝ} (hiso : CentredIsotropic μ X) (u : ι → ℝ) (hu : u ⬝ᵥ u = 1) :
    (∫ ω, (u ⬝ᵥ normalizedRow V X K ω)^2 ∂μ) = 1/K^2 := by
  let Z := fun ω => star (V : Matrix ι ι ℝ) *ᵥ X ω
  have h := (hiso.unitary V).second_moment u
  simp_rw [normalizedRow_dot, div_pow]
  rw [integral_div, h, hu]

omit [MeasurableSpace Ω] in
lemma normalizedRow_pointwise {X : Ω → ι → ℝ} (ω : Ω) {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {K b g : ℝ} (hK : 0 < K) (hb : b < 1)
    (hcap : K^2*Matrix.trace R + g*K^2*logParameter K*frobenius R ≤ b) :
    let x := upperNormalizedSpectrum R hR
    let Y := normalizedRow hR.isHermitian.eigenvectorUnitary X K
    let W := shiftVariable hR X K b
    let q := (1-b)/(K^2*frobenius R)
    q*(W ω - ∑ i, (x i * Y ω i)^2) ≤ W ω *
      ((∑ i, normalizedUpperEigenvalue x i * (Y ω i)^2) - (∑ i, x i) - g*logParameter K) := by
  let x := upperNormalizedSpectrum R hR
  let V := hR.isHermitian.eigenvectorUnitary
  let Y := normalizedRow V X K
  let Z := star (V : Matrix ι ι ℝ) *ᵥ X ω
  let W := shiftVariable hR X K b ω
  let F := frobenius R
  let A := K^2*F
  let U := ∑ i, (x i * Y ω i)^2
  let Q := ∑ i, normalizedUpperEigenvalue x i * (Y ω i)^2
  let τ := ∑ i, x i
  let L := logParameter K
  have hF : 0 < F := frobenius_pos hR
  have hA : 0 < A := mul_pos (sq_pos_of_pos hK) hF
  have hK2 : 0 < K^2 := sq_pos_of_pos hK
  have hW0 : 0 ≤ W := shiftVariable_nonneg hR X hb ω
  have hτ : F*τ = Matrix.trace R := by
    have h := trace_div_frobenius_eq_normalized_sum hR
    rw [mul_comm]
    exact ((div_eq_iff hF.ne').mp h).symm
  have hcap' : A*(τ+g*L) ≤ b := by
    have he : A*τ = K^2*Matrix.trace R := by
      dsimp only [A]
      rw [mul_assoc, hτ]
    have hc : A*(τ+g*L) = K^2*Matrix.trace R + g*K^2*logParameter K*frobenius R := by
      rw [mul_add, he]
      unfold A L F
      ring
    exact hc.trans_le hcap
  have hF2 : F^2 = ∑ i, hR.isHermitian.eigenvalues i ^ 2 := by
    unfold F
    rw [frobenius_eq_sqrt_trace_square hR.isHermitian,
      Real.sq_sqrt (trace_square_pos hR).le, real_spectral_trace_square hR.isHermitian]
  have hU : X ω ⬝ᵥ (upperSquareWeight R *ᵥ X ω) = K^2*U := by
    rw [upperSquareWeight_spectral hR, quadratic_conjugate_diagonal]
    unfold U
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (Z i)^2 * upperWeight hR.isHermitian.eigenvalues i = K^2*(x i*Y ω i)^2
    unfold upperWeight
    rw [← hF2]
    unfold x upperNormalizedSpectrum Y normalizedRow
    change (Z i)^2 * (hR.isHermitian.eigenvalues i^2/F^2) =
      K^2*(hR.isHermitian.eigenvalues i/F*(Z i/K))^2
    field_simp [hF.ne', hK.ne']
  have hQ : X ω ⬝ᵥ (upperFixedComparison R *ᵥ X ω) = A*Q := by
    rw [upperFixedComparison_normalized_spectral hR, Matrix.smul_mulVec, dotProduct_smul,
      quadratic_conjugate_diagonal, smul_eq_mul]
    change F*(∑ i, (Z i)^2 * normalizedUpperEigenvalue x i) = A*Q
    dsimp only [A,Q]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change F*(Z i ^ 2*normalizedUpperEigenvalue x i) =
      K^2*F*(normalizedUpperEigenvalue x i*(Z i/K)^2)
    field_simp [hK.ne']
  have hraw := upperShift_fixed_comparison hR (X ω)
  rw [hU,hQ] at hraw
  have hscale : (1-b)*upperShift R hR (X ω) = K^2*W := by
    unfold W shiftVariable
    field_simp [hK.ne']
  have hmain : W ≤ (1-b)*U+W*(A*Q) := by
    have hh := mul_le_mul_of_nonneg_left hraw (sub_pos.mpr hb).le
    have hmul : (1-b)*(K^2*U+upperShift R hR (X ω)*(A*Q)) =
        K^2*((1-b)*U+W*(A*Q)) := by
      rw [mul_add, ← mul_assoc (1-b) (upperShift R hR (X ω)), hscale]
      ring
    rw [hscale,hmul] at hh
    exact le_of_mul_le_mul_left hh hK2
  change ((1-b)/A)*(W-U) ≤ W*(Q-τ-g*L)
  apply le_of_mul_le_mul_right _ hA
  have heq : ((1-b)/A)*(W-U)*A = (1-b)*(W-U) := by field_simp
  rw [heq]
  have h := mul_le_mul_of_nonneg_left hcap' hW0
  nlinarith only [hmain,h]

end
end SingularValueBounds.KL.GeneralUpper
