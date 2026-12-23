import SingularValueBounds.LowerEntropy.Tilt
import SingularValueBounds.LowerSupport.Basic

/-! # A quadratic majorant for the positive part of the Gaussian weight -/

namespace SingularValueBounds.LowerEntropy

open MeasureTheory ProbabilityTheory Real Finset KL KL.GeneralUpper LowerSupport

noncomputable section

variable {ι : Type*} [Fintype ι]

lemma weight_majorant {s : ι → ℝ} (hs : ∀ i, 0 < 1-2*s i) (b : ι → ℝ)
    {k : ℝ} (hk : 0 < k) :
    let D := exp (∑ i, -log (1-2*s i)/2)
    let m := ∑ i, b i*((1-2*s i)⁻¹-1)
    let v := ∑ i, 2*(b i)^2/(1-2*s i)^2
    let V := fun g => max (weight b g) 0 * exp (∑ i, s i * (g i)^2)
    Integrable V (standardGaussian ι) ∧ (∫ g, V g ∂standardGaussian ι) ≤
      (m/2+(v+m^2)/(4*k)+k/4)*D := by
  intro D m v V
  obtain ⟨hw,hw₂,h₀,h₁,h₂⟩ := tilted_moments hs b
  have hp : 0 < D := exp_pos _
  have hi : Integrable (fun _ => (1 : ℝ)) (tilt s) :=
    Integrable.of_integral_ne_zero (h₀.trans_ne hp.ne')
  have hx := hw.sup (integrable_zero (ι → ℝ) ℝ (tilt s))
  refine ⟨(tilted_integrable s _).mp hx, ?_⟩
  let f := fun g => max (weight b g) 0
  have hm (w : ℝ) : max w 0 ≤ (1/2)*w + (1/(4*k))*w^2 + k/4*1 := by
    rw [max_le_iff]
    constructor <;> field_simp
    · linarith only [sq_nonneg (w-k)]
    · linarith only [sq_nonneg (w+k)]
  have hA := hw.const_mul (1/2)
  have hB := hw₂.const_mul (1/(4*k))
  have hC := hi.const_mul (k/4)
  have hbound := integral_mono (show Integrable f (tilt s) from hx)
    ((hA.add hB).add hC) (fun g => hm (weight b g))
  rw [integral_add' (hA.add hB) hC, integral_add' hA hB, integral_const_mul,
    integral_const_mul, integral_const_mul, h₀, h₁, h₂, tilted_integral] at hbound
  refine hbound.trans_eq ?_
  unfold m D v
  ring

private lemma log_tangent (q d : ℝ) (hd : 0 < d) : q ≤ exp (log d - 1 + 1/d*q) := by
  rw [show log d-1+1/d*q = log d+(1/d*q-1) by ring, exp_add, exp_log hd]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_one_le_exp _) hd.le)
  field_simp
  ring

/-- Bound the two tilted moments together by a separable prior. -/
private lemma prior_sum {x e a : ι → ℝ} {d : ℝ} (hd : 0 < d)
    (hx : ∑ i, (x i)^2 = 1) (he : ∀ i, a i = x i * e i)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, a i < 1) :
    let b := fun i => (x i)^2/a i
    let m := ∑ i, b i*((1-a i)⁻¹-1)
    let v := ∑ i, 2*(b i)^2/(1-a i)^2
    m/2+(v+m^2)/(4*(1.4*d))+(1.4*d)/4 ≤
      exp (∑ i, (x i)^2 * P d (e i) (a i)) := by
  intro b m v
  let t := fun i => x i/(1-a i)
  have hm : m = ∑ i, x i * t i := by
    apply sum_congr rfl
    intro i _
    unfold b t
    have := ha i
    have h := sub_pos.mpr (ha' i)
    field_simp
    ring
  have hcs := sum_mul_sq_le_sq_mul_sq univ x t
  rw [hx, one_mul, ← hm] at hcs
  let k := 1.4*d
  have hk : 0 < k := by unfold k; positivity
  have hv (i : ι) : (x i)^2 * P d (e i) (a i) =
      (x i)^2 * (log d - 1) + 1/d *
      (x i*t i/2 + (2*(b i)^2/(1-a i)^2 + t i^2)/(4*k) + k/4*(x i)^2) := by
    have hi : 0 < x i * e i := (he i) ▸ ha i
    have hn := left_ne_zero_of_mul hi.ne'
    have hn' := right_ne_zero_of_mul hi.ne'
    have hg : 0 < 1-x i*e i := by rw [← he]; exact sub_pos.mpr (ha' i)
    unfold b t P k
    rw [he i]
    field_simp
    ring
  have hp : (∑ i, (x i)^2 * P d (e i) (a i)) =
      log d-1 + 1/d*(m/2 + (v+∑ i,t i^2)/(4*k)+k/4) := by
    simp only [hv, sum_add_distrib, ← sum_div, ← mul_sum, ← sum_mul, hx, ← hm, one_mul, mul_one, v]
  rw [hp]
  exact le_trans (add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right (add_le_add le_rfl hcs) (by positivity))) le_rfl)
    (log_tangent _ d hd)

theorem gaussian_prior {x : ι → ℝ} {θ d : ℝ} (hd : 0 < d)
    (hx : ∑ i, (x i)^2 = 1)
    (ha : ∀ i, 0 < coef θ 0 (normalizedUpperMean x) (x i))
    (ha' : ∀ i, coef θ 0 (normalizedUpperMean x) (x i) < 1) :
    let a := fun i => coef θ 0 (normalizedUpperMean x) (x i)
    let b := fun i => (x i)^2 / a i
    let V := fun g => max (weight b g) 0 * exp (∑ i, a i/2 * (g i)^2)
    Integrable V (standardGaussian ι) ∧ (∫ g, V g ∂standardGaussian ι) ≤
      exp (LowerSupport.J x θ 0 + θ*(∑ i,x i) + prior x θ d) := by
  intro a b V
  have hs (i : ι) : 0 < 1-2*(a i/2) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact sub_pos.mpr (ha' i)
  obtain ⟨hi,he⟩ := weight_majorant hs b (show 0 < 1.4*d by positivity)
  simp only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  refine ⟨hi,he.trans ?_⟩
  rw [LowerSupport.J, sub_add_cancel, Real.exp_add, mul_comm (exp _)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact prior_sum (e := fun i => E θ 0 (normalizedUpperMean x) (x i))
    hd hx (fun i => rfl) ha ha'

end
end SingularValueBounds.LowerEntropy
