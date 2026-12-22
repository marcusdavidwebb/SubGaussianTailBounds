import SingularValueBounds.GeneralUpper.WeightedComparison
import SingularValueBounds.LowerEntropy.Prior
import SingularValueBounds.LowerEntropy.Hinge
import SingularValueBounds.Lower.GaussianRecurrence
import SingularValueBounds.UnitLower.Spectrum

/-! # The ordinary and weighted Gaussian tests for the lower resolvent -/

namespace SingularValueBounds.LowerEntropy

open MeasureTheory Real Finset Matrix KL LowerSupport

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {K L θ g ν M d : ℝ}
  {p : ι → ℝ}

def numerator (p : ι → ℝ) (X : Ω → ι → ℝ) (ω : Ω) :=
  GaussianPower.form (fun i => p i^2) (X ω)

def observable (p : ι → ℝ) (X : Ω → ι → ℝ) (K ν : ℝ) (ω : Ω) :=
  GaussianPower.form (fun i => compressionMatrix p p i i + ν*p i^2) (X ω) / K^2

private lemma coef_eq (θ ν : ℝ) (p : ι → ℝ) (i : ι) :
    coef θ ν (normalizedUpperMean p) (p i) =
      2*θ*(compressionMatrix p p i i + ν*p i^2) := by
  rw [SubGaussian.UnitLower.Normalized.compression_diag]
  unfold coef E normalizedUpperMean
  ring

theorem ordinary (hsg : SubGaussianMGF μ X K) (hm : Measurable X) (hK : 0 < K)
    (hp : SubGaussian.UnitLower.Normalized p) (hθ : 0 < θ) (hν : 0 ≤ ν) (hM : 0 < M*K^2*L)
    (hU : MemLp (numerator p X) 2 μ)
    (h₂ : (∫ ω, (numerator p X ω)^2 ∂μ) ≤ M*K^2*L)
    (hg : ∀ i, coef θ ν (normalizedUpperMean p) (p i) < 1)
    (hc : J p θ ν + log (M*K^2*L) ≤ θ*L*g) :
    Test μ (numerator p X) (observable p X K ν) ((∑ i,p i)+L*g) (2/θ) := by
  let A := fun i => compressionMatrix p p i i + ν*p i^2
  have ha (i) : 0 ≤ A i := add_nonneg (compressionMatrix_nonneg hp.pos p).diag_nonneg
    (mul_nonneg hν (sq_nonneg _))
  have he (i) : 2*K^2*(θ/K^2)*A i = coef θ ν (normalizedUpperMean p) (p i) := by
    rw [coef_eq]
    unfold A
    field_simp
  have hs (i) : 0 < 1-2*K^2*(θ/K^2)*A i := by rw [he]; exact sub_pos.mpr (hg i)
  obtain ⟨hi,hb⟩ := diagonal_quadratic_exponential_bound hsg hm A ha
    (θ/K^2) (by positivity) hs
  have hr (ω : Ω) : (θ/K^2)*(∑ i, A i*X ω i^2) = θ*observable p X K ν ω := by
    unfold observable GaussianPower.form A
    ring
  simp_rw [hr] at hi hb
  refine ordinary_test (J := J p θ ν + θ*(∑ i,p i)) hθ hM hU h₂ hi (hb.trans_eq ?_)
    (by linarith only [hc])
  rw [J,sub_add_cancel,exp_sum]
  apply prod_congr rfl
  intro i _
  rw [he, neg_div, exp_neg, ← log_sqrt (sub_nonneg.mpr (hg i).le),
    exp_log (sqrt_pos.mpr (sub_pos.mpr (hg i)))]

set_option maxHeartbeats 800000 in
theorem weighted (hsg : SubGaussianMGF μ X K) (hm : Measurable X) (hK : 0 < K)
    (hp : SubGaussian.UnitLower.Normalized p) (hθ : 0 < θ) (hd : 0 < d)
    (ha : ∀ i, 0 < coef θ 0 (normalizedUpperMean p) (p i))
    (hg : ∀ i, coef θ 0 (normalizedUpperMean p) (p i) < 1)
    (hc : J p θ 0 + prior p θ d + log (K^2) ≤ θ*L*g) :
    Test μ (numerator p X) (observable p X K 0) ((∑ i,p i)+L*g) (1/θ) := by
  let a := fun i => coef θ 0 (normalizedUpperMean p) (p i)
  let t := fun i => √(a i)/K
  let b := fun i => (p i)^2/a i
  have ha' (i : ι) : 0 < a i := ha i
  have ht (i : ι) : t i^2 = a i/K^2 := by
    unfold t
    rw [div_pow, Real.sq_sqrt (ha' i).le]
  have hb (i : ι) : 0 ≤ b i := div_nonneg (sq_nonneg _) (ha' i).le
  have he (i : ι) : K^2*t i^2/2 = a i/2 := by rw [ht]; field_simp
  obtain ⟨hi,hbound⟩ := gaussian_prior hd hp.norm ha hg
  obtain ⟨hfi,hfb⟩ := GeneralUpper.weighted_comparison_integral hsg hm he hb hi
  let F := fun ω => (∑ i, b i*(t i*X ω i)^2)*exp ((∑ i, (t i*X ω i)^2)/2)
  have h₁ (ω : Ω) : ∑ i, b i*(t i*X ω i)^2 = numerator p X ω / K^2 := by
    rw [numerator, GaussianPower.form, sum_div]
    apply sum_congr rfl
    intro i _
    rw [mul_pow, ht]
    unfold b
    field_simp [(ha' i).ne']
  have h₂ (ω : Ω) : (∑ i, (t i*X ω i)^2)/2 = observable p X K 0 ω / (1/θ) := by
    rw [observable, GaussianPower.form, sum_div, sum_div, sum_div]
    apply sum_congr rfl
    intro i _
    rw [mul_pow, ht, show a i = _ from coef_eq θ 0 p i]
    field_simp
  have h₃ : (fun ω => numerator p X ω * exp (observable p X K 0 ω / (1/θ))) =
      fun ω => K^2*F ω := by
    funext ω
    unfold F
    rw [h₁, h₂, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hK.ne')]
  have hfi' : Integrable F μ := hfi
  have hfb' : (∫ ω, F ω ∂μ) ≤ exp (J p θ 0 + θ*(∑ i,p i) + prior p θ d) := hfb.trans hbound
  constructor
  · positivity
  · rw [h₃]; exact hfi'.const_mul _
  · rw [h₃, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hfb' (sq_nonneg K)).trans ?_
    rw [← exp_log (sq_pos_of_pos hK), ← exp_add, exp_le_exp, one_div, div_inv_eq_mul]
    linarith only [hc]

end
end SingularValueBounds.LowerEntropy
