import SingularValueBounds.GeneralUpper.Signs

/-! Application of the signed-sum estimates to quadratic forms. -/
open Finset MeasureTheory
namespace SingularValueBounds.KL.GeneralUpper
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def gain (k : ℕ) (η : ℝ) := (2*(k:ℝ)+3)*(k+2) - (2*k+2)*η*k

private lemma gain_pos {η : ℝ} (hη : η ≤ 1) (k : ℕ) : 0 < gain k η := by
  unfold gain
  linarith only [mul_le_mul_of_nonneg_right hη (show 0 ≤ (2*(k:ℝ)+2)*k by positivity),
    Nat.cast_nonneg (α:=ℝ) k]

def signedPower (p y : ι → ℝ) (k : ℕ) (e : ι → Bool) :=
  (∑ i, sign (e i)*(p i*y i))^(2*(k+2))

private lemma signed_comparison (p y : ι → ℝ) (k : ℕ) :
    let N := (Fintype.card (ι → Bool) : ℝ)
    let η := ∑ i, (p i)^4
    N * gain k η * (∑ i, (p i * y i)^2)^(k+2) ≤
      ((k:ℝ)+2) * (∑ e, signedPower p y k e) +
        N * (4*k+4) * (∑ i, (p i)^4 * (y i)^(2*(k+2))) := by
  intro N η
  let U := ∑ i, (p i * y i)^2
  have hu : 0 ≤ U := sum_nonneg fun i _ => sq_nonneg _
  have hc : ((k:ℝ)+2) * (∑ i, (p i * y i)^4) * U^k ≤
      2 * (∑ i, (p i)^4 * (y i)^(2*(k+2))) + k * η * U^(k+2) := by
    unfold η
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (coordinate_power k (sq_nonneg (y i)) hu)
      (show 0 ≤ (p i)^4 by positivity)
    rw [← pow_mul, ← pow_mul, show 2*2 = 4 by decide] at h
    rw [mul_pow]
    linarith only [h]
  have hn : 0 ≤ N := by unfold N; positivity
  have hs := sign_lower (fun i => p i*y i) k
  change N * ((2*(k:ℝ)+3)*U^(k+2) - (2*k+2)*(∑ i, (p i*y i)^4)*U^k) ≤
    ∑ e, signedPower p y k e at hs
  unfold gain
  change _ * U^(k+2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (k:ℝ)+2 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ N * (2*(k:ℝ)+2) by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

set_option maxHeartbeats 1200000 in
theorem sign_average (p : ι → ℝ) (k : ℕ) {Y : Ω → ι → ℝ} (hm : Measurable Y)
    (hp : ∑ i, (p i)^2 = 1) {M : ℝ} (hM : 0 ≤ M)
    (hdir : ∀ u : ι → ℝ, u ⬝ᵥ u = 1 →
      Integrable (fun ω => (u ⬝ᵥ Y ω)^(2*(k+2))) μ ∧
        (∫ ω, (u ⬝ᵥ Y ω)^(2*(k+2)) ∂μ) ≤ M) :
    let η := ∑ i, (p i)^4
    let U := fun ω => ∑ i, (p i * Y ω i)^2
    Integrable (fun ω => U ω^(k+2)) μ ∧
      (∫ ω, U ω^(k+2) ∂μ) ≤ ((1+(2*k+2)*η)/(2*k+3))*M := by
  intro η U
  let N := (Fintype.card (ι → Bool) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hη : 0 ≤ η := sum_nonneg (fun i _ => by positivity)
  have hη' : η ≤ 1 := by
    rw [← hp]
    apply sum_le_sum
    intro i hi
    have h := single_le_sum (f:=fun j => (p j)^2) (fun j _ => sq_nonneg _) hi
    rw [hp] at h
    nlinarith [sq_nonneg (p i)]
  have hg := gain_pos hη' k
  have hs (e : ι → Bool) :
      Integrable (fun ω => signedPower p (Y ω) k e) μ ∧
        (∫ ω, signedPower p (Y ω) k e ∂μ) ≤ M := by
    have he : (fun i => sign (e i)*p i) ⬝ᵥ (fun i => sign (e i)*p i) = 1 := by
      simpa only [dotProduct, ← sq, mul_pow, sign_sq, one_mul] using hp
    simpa only [signedPower, dotProduct, mul_assoc] using hdir _ he
  have hc (i : ι) :
      Integrable (fun ω => (p i)^4 * (Y ω i)^(2*(k+2))) μ ∧
        (∫ ω, (p i)^4 * (Y ω i)^(2*(k+2)) ∂μ) ≤ (p i)^4*M := by
    have hi := hdir (Pi.single i 1) (by simp)
    simp only [single_dotProduct, one_mul] at hi
    refine ⟨hi.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi.2 (by positivity)
  have hi := (integrable_finsetSum univ (fun e _ => (hs e).1)).const_mul ((k:ℝ)+2)
  have hj := (integrable_finsetSum univ (fun i _ => (hc i).1)).const_mul (N*(4*k+4))
  have hU (ω : Ω) : 0 ≤ U ω := sum_nonneg (fun i _ => sq_nonneg _)
  have hu : Integrable (fun ω => N * gain k η * U ω^(k+2)) μ := by
    apply (hi.add hj).mono' (by unfold U; fun_prop)
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_pos hn hg).le (pow_nonneg (hU ω) _))]
    exact signed_comparison p (Y ω) k
  have h := integral_mono hu (hi.add hj) (fun ω => signed_comparison p (Y ω) k)
  rw [integral_const_mul, integral_add' hi hj, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun e _ => (hs e).1), integral_finsetSum _ (fun i _ => (hc i).1)] at h
  have h₁ := sum_le_sum (s:=univ) (fun e _ => (hs e).2)
  rw [sum_const, nsmul_eq_mul, card_univ] at h₁
  have h₂ := sum_le_sum (s:=univ) (fun i _ => (hc i).2)
  rw [← sum_mul] at h₂
  have h₃ := add_le_add
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (k:ℝ)+2 by positivity))
    (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ N*(4*k+4) by positivity))
  constructor
  · simpa only [← mul_assoc, inv_mul_cancel₀ (mul_pos hn hg).ne', one_mul] using
      hu.const_mul (N*gain k η)⁻¹
  apply (mul_le_mul_iff_right₀ (mul_pos hn hg)).mp
  refine h.trans (h₃.trans ?_)
  change ((k:ℝ)+2) * (N*M) + N*(4*k+4)*(η*M) ≤ _
  have h₄ : 0 ≤ M*k*(2*k+2)^2*η*(1-η) := by
    have := sub_nonneg.mpr hη'
    positivity
  unfold gain
  field_simp
  linarith only [h₄]

end
end SingularValueBounds.KL.GeneralUpper
