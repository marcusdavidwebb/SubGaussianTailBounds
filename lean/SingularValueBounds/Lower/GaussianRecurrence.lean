import SingularValueBounds.Lower.GaussianLinear
import SingularValueBounds.GeneralUpper.GaussianWeight

/-!
# A recurrence for moments of a weighted Gaussian sum of squares

For the MGF M, let Aᵢ(t) = dᵢ M(t)/(1−2dᵢt). Then M' = ∑ Aᵢ.
Differentiating (1−2dᵢt) Aᵢ = dᵢ M only at zero gives the recurrence.
-/
open MeasureTheory ProbabilityTheory Real Filter Topology Finset
namespace SingularValueBounds.KL.GaussianPower
noncomputable section
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1200000

def form (d g : ι → ℝ) : ℝ := ∑ i, d i * (g i)^2
def M (d : ι → ℝ) := mgf (form d) (standardGaussian ι)
def A (d : ι → ℝ) (i : ι) (t : ℝ) := d i * M d t / (1-2*t*d i)
def moment (d : ι → ℝ) (k : ℕ) := iteratedDeriv k (M d) 0
def term (d : ι → ℝ) (i : ι) (k : ℕ) := iteratedDeriv k (A d i) 0

lemma near (d : ι → ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < 1-2*t*d i := by
  rw [Filter.eventually_all]
  intro i
  exact (show Continuous (fun t : ℝ => 1-2*t*d i) by fun_prop).continuousAt.eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1-2*0*d i))

lemma interior_zero (d : ι → ℝ) :
    0 ∈ interior (integrableExpSet (form d) (standardGaussian ι)) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [near d] with t ht
  change Integrable (fun g => exp (t * form d g)) (standardGaussian ι)
  simpa only [form, mul_sum, mul_assoc] using standardGaussian_integrable_exp_sum_sq
    (fun i => t * d i) (fun i => by rw [← mul_assoc]; exact ht i)

lemma analytic_M (d : ι → ℝ) : AnalyticAt ℝ (M d) 0 := analyticAt_mgf (interior_zero d)

lemma analytic_A (d : ι → ℝ) (i : ι) : AnalyticAt ℝ (A d i) 0 := by
  exact (analyticAt_const.mul (analytic_M d)).div (by fun_prop) (by norm_num)

lemma moment_eq (d : ι → ℝ) (k : ℕ) :
    moment d k = ∫ g, form d g ^ k ∂standardGaussian ι :=
  iteratedDeriv_mgf_zero (interior_zero d) k

lemma moment_zero (d : ι → ℝ) : moment d 0 = 1 := by
  rw [moment_eq]; simp

lemma term_zero (d : ι → ℝ) (i : ι) : term d i 0 = d i := by
  have h : M d 0 = 1 := by simpa [moment] using moment_zero d
  simp [term, A, h]

lemma term_succ (d : ι → ℝ) (i : ι) (k : ℕ) :
    term d i (k+1) = d i * moment d (k+1) + 2*d i*(k+1:ℝ)*term d i k := by
  have he : A d i =ᶠ[𝓝 (0:ℝ)]
      fun t => d i * M d t + 2*d i * (t * A d i t) := by
    filter_upwards [near d] with t ht
    have h : A d i t * (1-2*t*d i) = d i * M d t :=
      div_mul_cancel₀ _ (ht i).ne'
    linear_combination h
  have hf : AnalyticAt ℝ (fun t => d i * M d t) 0 := analyticAt_const.mul (analytic_M d)
  have hg : AnalyticAt ℝ (fun t => 2*d i * (t * A d i t)) 0 :=
    analyticAt_const.mul (analyticAt_id.mul (analytic_A d i))
  unfold term moment
  rw [(he.iteratedDeriv (k+1)).eq_of_nhds, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_linear_factor (analytic_A d i)]
  ring

lemma deriv_M (d : ι → ℝ) : deriv (M d) =ᶠ[𝓝 (0:ℝ)] fun t => ∑ i, A d i t := by
  filter_upwards [near d, isOpen_interior.mem_nhds (interior_zero d)] with t ht h
  have hg (i) : 0 < 1 - 2*(t*d i) := by rw [← mul_assoc]; exact ht i
  let f (i : ι) (x : ℝ) := exp (t*d i*x^2)
  have hf (i) : 0 < ∫ x, f i x ∂gaussianReal 0 1 := by
    dsimp [f]
    rw [standardGaussian_integral_exp_sq _ (hg i)]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (hg i))
  have hQ := GeneralUpper.integral_weight d f (fun i => (1-2*(t*d i))⁻¹)
    (fun i => inv_pos.mpr (hg i)) hf (fun i => GeneralUpper.gaussian_quadratic _ (hg i))
  have hprod (g : ι → ℝ) : ∏ i, f i (g i) = exp (t * form d g) := by
    simp only [f, form, ← Real.exp_sum, mul_sum, mul_assoc]
  have hweight (g : ι → ℝ) : GeneralUpper.weight d g = form d g - ∑ i, d i := by
    simp [GeneralUpper.weight, form, mul_sub, sum_sub_distrib]
  simp_rw [hprod] at hQ
  have hi : Integrable (fun g => exp (t * form d g)) (standardGaussian ι) :=
    (show t ∈ integrableExpSet (form d) (standardGaussian ι) from interior_subset h)
  have heq (g : ι → ℝ) : form d g * exp (t * form d g) =
      GeneralUpper.weight d g * exp (t * form d g) + (∑ i, d i) * exp (t * form d g) := by
    rw [hweight]; ring
  rw [M, (hasDerivAt_mgf h).deriv]
  simp_rw [heq]
  rw [integral_add hQ.1 (hi.const_mul _), hQ.2, integral_const_mul,
    sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change d i * ((1-2*(t*d i))⁻¹ - 1) * M d t + d i * M d t = A d i t
  unfold A
  rw [mul_assoc (2:ℝ) t, div_eq_mul_inv]
  ring

lemma moment_succ (d : ι → ℝ) (k : ℕ) : moment d (k+1) = ∑ i, term d i k := by
  unfold moment term
  rw [iteratedDeriv_succ', ((deriv_M d).iteratedDeriv k).eq_of_nhds,
    iteratedDeriv_fun_sum (fun i _ => (analytic_A d i).contDiffAt)]

lemma moment_one (d : ι → ℝ) : moment d 1 = ∑ i, d i := by
  rw [moment_succ]; simp only [term_zero]

lemma moment_two (d : ι → ℝ) : moment d 2 = (∑ i, d i)^2 + 2 * ∑ i, d i ^ 2 := by
  have he (i) : term d i 1 = d i * (∑ j, d j) + 2 * d i ^ 2 := by
    rw [term_succ, term_zero, moment_one]
    push_cast
    ring
  rw [moment_succ]
  simp only [he, sum_add_distrib, ← sum_mul, ← mul_sum, sq]

lemma moment_three (d : ι → ℝ) :
    moment d 3 = (∑ i, d i)^3 + 6 * (∑ i, d i) * (∑ i, d i^2) + 8 * ∑ i, d i^3 := by
  have he (i) : term d i 2 =
      d i * moment d 2 + (4 * (∑ j, d j)) * d i ^ 2 + 8 * d i ^ 3 := by
    rw [term_succ, term_succ, term_zero, moment_one]
    push_cast
    ring
  rw [moment_succ]
  simp only [he, sum_add_distrib, ← sum_mul, ← mul_sum, moment_two]
  ring

lemma term_nonneg {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (k : ℕ) (i : ι) : 0 ≤ term d i k := by
  induction k generalizing i with
  | zero => rw [term_zero]; exact hd i
  | succ k ih =>
    rw [term_succ, moment_succ]
    have hi := ih i
    have hi' := hd i
    have hs : 0 ≤ ∑ j, term d j k := sum_nonneg fun j _ => ih j
    positivity

theorem moment_step {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {D : ℝ} (hmax : ∀ i, d i ≤ D)
    (k : ℕ) : moment d (k+2) ≤ ((∑ i, d i) + 2*D*(k+1:ℝ)) * moment d (k+1) := by
  rw [moment_succ d (k+1), add_mul, sum_mul, moment_succ d k, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [term_succ, moment_succ d k]
  have hi := term_nonneg hd k i
  gcongr
  exact hmax i

end
end SingularValueBounds.KL.GaussianPower
