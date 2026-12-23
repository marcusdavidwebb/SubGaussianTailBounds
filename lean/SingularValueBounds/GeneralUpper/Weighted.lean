import SingularValueBounds.GeneralUpper.GaussianWeight

/-!
# Weighted Gaussian comparison

The centered polynomial weight need not be positive. Integrate its
positive part against the row MGF and bound the discarded negative part
with a second Gaussian integral.
-/
open MeasureTheory ProbabilityTheory Real
namespace SingularValueBounds.KL.GeneralUpper
noncomputable section
variable {ι : Type*} [Fintype ι]

def detFactor (s : ι → ℝ) := ∏ i, (√(1-2*s i))⁻¹

def weightedBound (s b : ι → ℝ) (l : ℝ) :=
  (∑ i, b i * ((1 - 2*s i)⁻¹-1)) * detFactor s +
    exp ((∑ i, l*b i)-1)/l * detFactor (fun i => s i - l*b i)

private lemma linear_weight (t b : ι → ℝ) :
    Integrable (fun g => weight b g * exp (∑ i, t i * g i)) (standardGaussian ι) ∧
    (∫ g, weight b g * exp (∑ i, t i * g i) ∂standardGaussian ι) =
      (∑ i, b i * t i^2) * exp ((∑ i, t i^2)/2) := by
  have h := integral_weight b (fun i x => exp (t i*x)) (fun i => 1+t i^2)
    (by intro i; positivity)
    (by intro i; rw [standardGaussian_integral_exp]; positivity) (fun i => gaussian_linear _)
  simp only [← Real.exp_sum, add_sub_cancel_left] at h
  rw [standardGaussian_integral_exp_sum] at h
  exact h

private lemma square_weight (s b : ι → ℝ) (hs : ∀ i, 0 < 1-2*s i) :
    Integrable (fun g => weight b g * exp (∑ i, s i * (g i)^2)) (standardGaussian ι) ∧
    (∫ g, weight b g * exp (∑ i, s i * (g i)^2) ∂standardGaussian ι) =
      (∑ i, b i * ((1 - 2*s i)⁻¹-1)) * detFactor s := by
  have h := integral_weight b (fun i x => exp (s i*x^2)) (fun i => (1-2*s i)⁻¹)
    (fun i => inv_pos.mpr (hs i))
    (by intro i; rw [standardGaussian_integral_exp_sq _ (hs i)]
        exact inv_pos.mpr (Real.sqrt_pos.2 (hs i)))
    (fun i => gaussian_quadratic _ (hs i))
  simp only [← Real.exp_sum] at h
  rw [standardGaussian_integral_exp_sum_sq s hs] at h
  exact h

private lemma posPart_bound {l w : ℝ} (hl : 0 < l) :
    max w 0 ≤ w + exp (-l*w-1)/l := by
  rw [max_le_iff]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have h : -w ≤ exp (-l*w-1)/l :=
    (le_div_iff₀ hl).mpr (by linarith [Real.add_one_le_exp (-l*w-1)])
  linarith

private lemma integrable_max {f v : (ι → ℝ) → ℝ}
    (hi : Integrable (fun g => f g * exp (v g)) (standardGaussian ι)) :
    Integrable (fun g => max (f g) 0 * exp (v g)) (standardGaussian ι) := by
  convert! hi.sup (integrable_zero _ _ _) using 1
  ext g
  change max (f g) 0 * exp (v g) = max (f g * exp (v g)) 0
  rcases le_total 0 (f g) with h|h
  · rw [max_eq_left h, max_eq_left (mul_nonneg h (exp_nonneg _))]
  · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonpos_of_nonneg h (exp_nonneg _)), zero_mul]

lemma weighted_gaussian_upper {s b : ι → ℝ} (hs : ∀ i, 0 < 1-2*s i)
    (hb : ∀ i, 0 ≤ b i) {l : ℝ} (hl : 0 < l) :
    Integrable (fun g => max (weight b g) 0 * exp (∑ i, s i * (g i)^2)) (standardGaussian ι) ∧
    (∫ g, max (weight b g) 0 * exp (∑ i, s i * (g i)^2) ∂standardGaussian ι) ≤
      weightedBound s b l := by
  let c := exp ((∑ i, l*b i)-1)/l
  let r (i : ι) := s i - l*b i
  have hr (i : ι) : 0 < 1-2*r i := by
    unfold r
    linarith [hs i, mul_nonneg hl.le (hb i)]
  obtain ⟨hi,he⟩ := square_weight s b hs
  have hpos : Integrable (fun g => max (weight b g) 0 * exp (∑ i, s i * (g i)^2))
      (standardGaussian ι) := by
    exact integrable_max hi
  refine ⟨hpos, ?_⟩
  have hci := (standardGaussian_integrable_exp_sum_sq r hr).const_mul c
  apply le_trans (integral_mono hpos (hi.add hci) ?_)
  · rw [integral_add' hi hci, he, integral_const_mul, standardGaussian_integral_exp_sum_sq r hr]
    exact le_rfl
  intro g
  simp only [Pi.add_apply]
  have h := mul_le_mul_of_nonneg_right (posPart_bound (w := weight b g) hl)
    (exp_nonneg (∑ i, s i * (g i)^2))
  apply h.trans
  rw [add_mul]
  apply add_le_add le_rfl
  apply le_of_eq
  unfold c r
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add]
  unfold weight
  congr 2
  simp only [mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib, Finset.mul_sum, neg_mul, mul_assoc,
    Finset.sum_neg_distrib]
  ring

lemma weighted_gaussian_lower (t b : ι → ℝ) :
    Integrable (fun g => max (weight b g) 0 * exp (∑ i, t i * g i)) (standardGaussian ι) ∧
    (∑ i, b i * t i^2) * exp ((∑ i, t i^2)/2) ≤
      (∫ g, max (weight b g) 0 * exp (∑ i, t i * g i) ∂standardGaussian ι) := by
  obtain ⟨hi, he⟩ := linear_weight t b
  have hpos : Integrable (fun g => max (weight b g) 0 * exp (∑ i, t i * g i))
      (standardGaussian ι) := by
    exact integrable_max hi
  refine ⟨hpos, he ▸ ?_⟩
  exact integral_mono hi hpos (fun g =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))

end
end SingularValueBounds.KL.GeneralUpper
