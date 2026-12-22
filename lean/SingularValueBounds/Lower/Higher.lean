import SingularValueBounds.Lower.GaussianAverage

/-! # Interpolation of a higher moment with the mean -/
open MeasureTheory ProbabilityTheory Finset
open scoped Matrix
namespace SingularValueBounds.KL.GaussianPower
noncomputable section

private lemma power_tangent {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 2 ≤ k) :
    k*x^2 ≤ (k:ℝ)-2 + 2*x^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 0 ≤ (x-1)*(2*x^k-1-x) := by
      rcases le_total x 1 with h | h
      · have he : x^k ≤ x := by
          simpa using pow_le_pow_of_le_one hx h (show 1 ≤ k by omega)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have he : x ≤ x^k := by
          simpa using pow_le_pow_right₀ h (show 1 ≤ k by omega)
        exact mul_nonneg (by linarith) (by linarith)
    rw [Nat.cast_succ, pow_succ x k]
    linarith only [hstep, ih]

lemma power_interpolation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q : Ω → ℝ} {k : ℕ} (hk : 2 ≤ k) (h0 : ∀ ω, 0 ≤ Q ω)
    (h1 : Integrable Q μ) (h3 : Integrable (fun ω => Q ω^3) μ)
    (hj : Integrable (fun ω => Q ω^(k+1)) μ)
    {a t : ℝ} (ht : 0 < t) (ha : (∫ ω, Q ω ∂μ) ≤ a)
    (hh : (∫ ω, Q ω^(k+1) ∂μ) ≤ a*t^k) :
    (∫ ω, Q ω^3 ∂μ) ≤ a*t^2 := by
  have hp (ω) : ((k:ℝ)/t^2) * Q ω^3 ≤
      (k-2:ℝ)*Q ω + (2/t^k)*Q ω^(k+1) := by
    have h := mul_le_mul_of_nonneg_right (power_tangent (div_nonneg (h0 ω) ht.le) hk) (h0 ω)
    rw [div_pow, div_pow] at h
    rw [pow_succ (Q ω) k]
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have h := integral_mono (h3.const_mul ((k:ℝ)/t^2))
    ((h1.const_mul (k-2:ℝ)).add (hj.const_mul (2/t^k))) hp
  simp only [Pi.add_apply] at h
  rw [integral_add (h1.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hle := h.trans (add_le_add (mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ (k-2:ℝ)))
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/t^k)))
  have he : (k-2:ℝ)*a + 2/t^k*(a*t^k) = k/t^2*(a*t^2) := by field_simp; ring
  rw [he] at hle
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (k:ℝ)/t^2)).mp hle

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {K : ℝ}

omit [MeasurableSpace Ω] in
lemma form_eq_quad [DecidableEq ι] (d : ι → ℝ) (X : Ω → ι → ℝ) :
    (fun ω => form d (X ω)) = quadraticForm (Matrix.diagonal d) X := by
  classical
  funext ω
  simp only [quadraticForm, form, Matrix.mulVec_diagonal, dotProduct]
  exact sum_congr rfl fun i _ => by ring

theorem cubic_of_higher (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X)
    (hK : 1 ≤ K) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {a D t : ℝ}
    (ha : ∑ i, d i ≤ a) (hD : 0 ≤ D) (hmax : ∀ i, d i ≤ D) (ht : 0 < t)
    {k : ℕ} (hk : 2 ≤ k)
    (hcert : 2 * Real.exp (-((k:ℝ)+1)) * (2*((k:ℝ)+1)*K^2)^(k+1) *
      (∏ i ∈ range k, (a + 2*D*(i+1:ℝ))) ≤ oddProduct (k+1)*t^k) :
    (∫ ω, form d (X ω)^3 ∂μ) ≤ a*t^2 := by
  classical
  obtain ⟨hi, hh⟩ := higher hsg hiso hK hd (show 0 < k by omega)
  have ha0 := (sum_nonneg fun i _ => hd i).trans ha
  have hK0 := zero_lt_one.trans_le hK
  have hmean : (∫ ω, form d (X ω) ∂μ) ≤ a := by
    rw [form_eq_quad d X, hiso.quadratic_mean, Matrix.trace_diagonal]
    exact ha
  have h1 : Integrable (fun ω => form d (X ω)) μ := by
    rw [form_eq_quad d X]
    exact (hsg.quadratic_memLp_two _).integrable (by norm_num)
  refine power_interpolation hk (fun ω => form_nonneg hd (X ω)) h1 (cubic hsg hiso hK hd).1
    hi ht hmean ?_
  apply (mul_le_mul_iff_right₀ (oddProduct_pos (k+1))).mp
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (moment_bound hd ha hD hmax k) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left hcert ha0]

end
end SingularValueBounds.KL.GaussianPower
