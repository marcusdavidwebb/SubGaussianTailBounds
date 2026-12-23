import SingularValueBounds.GeneralUpper.Shift
import SingularValueBounds.GeneralUpper.Fourth
import SingularValueBounds.GeneralUpper.SignAverage
import SingularValueBounds.GeneralUpper.UniformPower

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators NNReal

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1200000

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : ι → ℝ} {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p g q : ℝ}

def unshiftedQuadratic (x : ι → ℝ) (Y : Ω → ι → ℝ) (ω : Ω) : ℝ :=
  ∑ i, (x i * Y ω i)^2

def momentGain (j : ℕ) (η : ℝ) : ℝ :=
  (1+(2*(j:ℝ)-2)*η)/(2*(j:ℝ)-1)

omit [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω] in
lemma unshiftedQuadratic_nonneg (x : ι → ℝ) (Y : Ω → ι → ℝ) (ω : Ω) :
    0 ≤ unshiftedQuadratic x Y ω := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private def momentK (L : ℝ) : ℝ := Real.exp (L-1)

private lemma momentK_log (L : ℝ) : logParameter (momentK L) = L := by
  rw [logParameter, momentK, Real.log_exp]
  ring

private lemma momentK_square {L p : ℝ} (hp : p = Real.exp (2-2*L)) :
    momentK L ^ 2 * p = 1 := by
  rw [hp, momentK, sq, ← Real.exp_add, ← Real.exp_add]
  rw [show (L-1)+(L-1)+(2-2*L)=0 by ring,Real.exp_zero]

private lemma momentK_ge_one (hL : 1 ≤ L) : 1 ≤ momentK L :=
  Real.one_le_exp_iff.mpr (sub_nonneg.mpr hL)

private lemma rescaled_scalar (D : ShiftData μ x Y X L p g q)
    (u : ι → ℝ) (hu : u ⬝ᵥ u = 1) :
    HasSubgaussianMGF (fun ω => momentK L * (u ⬝ᵥ Y ω))
      ⟨momentK L ^2,sq_nonneg _⟩ μ ∧
        (∫ ω, (momentK L * (u ⬝ᵥ Y ω))^2 ∂μ) = 1 := by
  constructor
  · constructor
    · intro t
      simpa only [mul_assoc] using D.hsg.integrable_exp u (t*momentK L)
    · intro t
      have hm := D.hsg.mgf_bound u (t*momentK L)
      rw [hu] at hm
      change (∫ ω, Real.exp (t*(momentK L*(u ⬝ᵥ Y ω))) ∂μ) ≤
        Real.exp (momentK L^2*t^2/2)
      simpa only [mul_assoc, mul_pow, one_pow, mul_one, mul_comm (t^2)] using hm
  · simp_rw [mul_pow]
    rw [integral_const_mul, D.hiso u hu, momentK_square D.hp]

lemma unshifted_second (D : ShiftData μ x Y X L p g q) {η : ℝ}
    (hη : (∑ i, (x i)^4) ≤ η) :
    Integrable (fun ω => (unshiftedQuadratic x Y ω)^2) μ ∧
    (∫ ω, (unshiftedQuadratic x Y ω)^2 ∂μ) ≤
      momentGain 2 η * (p*(p+2*slopeScale L)) := by
  let K := momentK L
  have hK0 : 0 < K := Real.exp_pos _
  have hp : K^2*p = 1 := momentK_square D.hp
  have hp0 : 0 < p := by rw [D.hp]; positivity
  have hB0 : 0 < slopeScale L := scale_pos (zero_lt_one.trans_le D.hL)
  let M := p*(p+2*slopeScale L)
  have hdir (u : ι → ℝ) (hu : u ⬝ᵥ u = 1) :
      Integrable (fun ω => (u ⬝ᵥ Y ω)^(2*(0+2))) μ ∧
      (∫ ω, (u ⬝ᵥ Y ω)^(2*(0+2)) ∂μ) ≤ M := by
    refine ⟨D.hsg.directional_integrable_pow _ _, ?_⟩
    have hs := rescaled_scalar D u hu
    have h := scalar_fourth hs.1 (momentK_ge_one D.hL) hs.2
    change (∫ ω, (K * (u ⬝ᵥ Y ω))^4 ∂μ) ≤ 1+4*1.113^2*K^2*logParameter K at h
    simp_rw [mul_pow] at h
    rw [integral_const_mul, show logParameter K = L from momentK_log L] at h
    apply (mul_le_mul_iff_right₀ (pow_pos hK0 4)).mp
    have he : K^4*M = 1+4*1.113^2*K^2*L := by
      unfold M slopeScale
      calc
        _ = (K^2*p)*(K^2*p+4*1.113^2*K^2*L) := by ring
        _ = _ := by rw [hp,one_mul]
    rw [he]
    exact h
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨hi, hu⟩ := sign_average x 0 D.hY D.h2 hM hdir
  refine ⟨hi, hu.trans ?_⟩
  have hh := div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hη (by norm_num : (0:ℝ)≤2)) 1)
    (by norm_num : (0:ℝ)≤3)
  exact mul_le_mul_of_nonneg_right (by norm_num [momentGain]; exact hh) hM

lemma unshifted_higher (D : ShiftData μ x Y X L p g q) {η M : ℝ}
    (hη : (∑ i, (x i)^4) ≤ η) {k : ℕ} (hk : 0 < k)
    (hM : 5^k ≤ M)
    (hExp : 2*(2*((k:ℝ)+1))^(k+1)*Real.exp (-(k+1:ℝ)) ≤ M) :
    Integrable (fun ω => (unshiftedQuadratic x Y ω)^(k+1)) μ ∧
    (∫ ω, (unshiftedQuadratic x Y ω)^(k+1) ∂μ) ≤
      momentGain (k+1) η * (p*L^k*M) := by
  let K := momentK L
  have hK0 : 0 < K := Real.exp_pos _
  have hp : K^2*p = 1 := momentK_square D.hp
  have hp0 : 0 < p := by rw [D.hp]; positivity
  have hL0 : 0 < L := zero_lt_one.trans_le D.hL
  have hM0 : 0 ≤ M := (by positivity : 0 ≤ (5:ℝ)^k).trans hM
  let A := p*L^k*M
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hdir (u : ι → ℝ) (hu : u ⬝ᵥ u = 1) :
      Integrable (fun ω => (u ⬝ᵥ Y ω)^(2*(n+2))) μ ∧
      (∫ ω, (u ⬝ᵥ Y ω)^(2*(n+2)) ∂μ) ≤ A := by
    refine ⟨D.hsg.directional_integrable_pow _ _, ?_⟩
    have hs := rescaled_scalar D u hu
    have h := scalar_even hs.1 (momentK_ge_one D.hL) hs.2 hk hM hExp
    change (∫ ω, (K * (u ⬝ᵥ Y ω))^(2*(n+2)) ∂μ) ≤
      M*(K^2)^(n+1)*(logParameter K)^(n+1) at h
    simp_rw [mul_pow] at h
    rw [integral_const_mul, show logParameter K = L from momentK_log L] at h
    apply (mul_le_mul_iff_right₀ (pow_pos hK0 (2*(n+2)))).mp
    have he : K^(2*(n+2))*A = M*(K^2)^(n+1)*L^(n+1) := by
      rw [pow_mul, show n+2 = n+1+1 by omega, pow_succ]
      change ((K^2)^(n+1)*K^2)*(p*L^(n+1)*M) = _
      calc
        _ = (K^2*p)*(M*(K^2)^(n+1)*L^(n+1)) := by ring
        _ = _ := by rw [hp,one_mul]
    rw [he]
    exact h
  obtain ⟨hi, hu⟩ := sign_average x n D.hY D.h2 hA hdir
  refine ⟨hi, hu.trans ?_⟩
  have hη' := mul_le_mul_of_nonneg_left hη (show 0 ≤ 2*(n:ℝ)+2 by positivity)
  have hh := div_le_div_of_nonneg_right (add_le_add_right hη' 1)
    (show 0 ≤ 2*(n:ℝ)+3 by positivity)
  apply mul_le_mul_of_nonneg_right _ hA
  have he : momentGain (n+1+1) η = (1+(2*(n:ℝ)+2)*η)/(2*(n:ℝ)+3) := by
    unfold momentGain
    push_cast
    ring
  rwa [he]

end
end SingularValueBounds.KL.GeneralUpper
