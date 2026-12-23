import SingularValueBounds.Lower.GaussianRecurrence
import SingularValueBounds.GeneralUpper.UniformPower
import SingularValueBounds.QuadraticForms.Bounds

/-! # Averaging arbitrary directional moments in a Gaussian direction -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Matrix
namespace SingularValueBounds.KL.GaussianPower
noncomputable section
set_option maxHeartbeats 1200000
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {K : ℝ}

lemma form_nonneg {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (g : ι → ℝ) : 0 ≤ form d g :=
  sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _)

theorem average (hsg : SubGaussianMGF μ X K) (hm : Measurable X)
    {k : ℕ} {C : ℝ}
    (hdir : ∀ u : ι → ℝ, (∫ ω, (u ⬝ᵥ X ω) ^ (2*k) ∂μ) ≤ C * (u ⬝ᵥ u)^k)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Integrable (fun ω => form d (X ω)^k) μ ∧
      oddProduct k * (∫ ω, form d (X ω)^k ∂μ) ≤ C * moment d k := by
  let a := fun i => Real.sqrt (d i)
  have ha (i) : a i ^ 2 = d i := Real.sq_sqrt (hd i)
  let F (ω : Ω) (g : ι → ℝ) := (∑ i, a i * g i * X ω i)^(2*k)
  have hF : Measurable (Function.uncurry F) := by
    dsimp [F, Function.uncurry]
    fun_prop
  have hpos (ω g) : 0 ≤ F ω g := by
    dsimp [F]
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hin (g) : Integrable (fun ω => F ω g) μ := by
    simpa only [F, dotProduct] using hsg.directional_integrable_pow (fun i => a i * g i) (2*k)
  have hinner (g : ι → ℝ) : (∫ ω, F ω g ∂μ) ≤ C * form d g ^ k := by
    simpa only [F, form, dotProduct, ← sq, mul_pow, ha] using hdir (fun i => a i * g i)
  have hdom := (integrable_pow_of_mem_interior_integrableExpSet (interior_zero d) k).const_mul C
  have hi : Integrable (Function.uncurry F) (μ.prod (standardGaussian ι)) := by
    refine (integrable_prod_iff' hF.aestronglyMeasurable).2 ⟨Eventually.of_forall hin, ?_⟩
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hpos _ _)]
    apply hdom.mono' hF.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    filter_upwards [] with g
    change ‖∫ ω, F ω g ∂μ‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => hpos ω g)]
    exact hinner g
  have hout (ω) : (∫ g, F ω g ∂standardGaussian ι) = oddProduct k * form d (X ω)^k := by
    have he (g : ι → ℝ) : F ω g = (∑ i, (a i * X ω i) * g i)^(2*k) := by
      dsimp only [F]
      congr 1
      apply sum_congr rfl
      intro i _
      ring
    simp_rw [he]
    rw [gaussian_linear_even]
    simp only [mul_pow, ha, form]
  constructor
  · have h := hi.integral_prod_left.const_mul (oddProduct k)⁻¹
    simpa only [Function.uncurry_apply_pair, hout, inv_mul_cancel_left₀ (oddProduct_pos k).ne'] using h
  · rw [moment_eq, ← integral_const_mul, ← integral_const_mul]
    simp_rw [← hout]
    rw [integral_integral_swap hi]
    exact integral_mono hi.integral_prod_right hdom hinner

omit [IsProbabilityMeasure μ] in
theorem homogeneous {k : ℕ} (hk : 0 < k) {C : ℝ}
    (h : ∀ v : ι → ℝ, v ⬝ᵥ v = 1 → (∫ ω, (v ⬝ᵥ X ω)^(2*k) ∂μ) ≤ C)
    (u : ι → ℝ) : (∫ ω, (u ⬝ᵥ X ω)^(2*k) ∂μ) ≤ C * (u ⬝ᵥ u)^k := by
  by_cases hu : u = 0
  · simp [hu, hk.ne', (show 2*k ≠ 0 by omega)]
  have hu2 : 0 < u ⬝ᵥ u := by
    simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hu
  let r := Real.sqrt (u ⬝ᵥ u)
  have hr : 0 < r := Real.sqrt_pos.2 hu2
  have hr2 : r ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu2.le
  let v := r⁻¹ • u
  have hv : v ⬝ᵥ v = 1 := by
    simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← hr2]
    field_simp
  have he (ω) : (u ⬝ᵥ X ω)^(2*k) = r^(2*k) * (v ⬝ᵥ X ω)^(2*k) := by
    rw [← mul_pow, show r * (v ⬝ᵥ X ω) = u ⬝ᵥ X ω by
      simp only [v, smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']]
  simp_rw [he]
  rw [integral_const_mul, pow_mul, hr2, mul_comm C]
  exact mul_le_mul_of_nonneg_left (h v hv) (pow_nonneg hu2.le _)

theorem cubic (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1 ≤ K)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Integrable (fun ω => form d (X ω)^3) μ ∧
      15 * (∫ ω, form d (X ω)^3 ∂μ) ≤ 25*(K^2)^2*(logParameter K)^2 *
        ((∑ i, d i)^3 + 6*(∑ i, d i)*(∑ i, d i^2) + 8*∑ i, d i^3) := by
  have hdir (u : ι → ℝ) (hu : u ⬝ᵥ u = 1) :
      (∫ ω, (u ⬝ᵥ X ω)^(2*3) ∂μ) ≤ 25*(K^2)^2*(logParameter K)^2 := by
    have hs : HasSubgaussianMGF (fun ω => u ⬝ᵥ X ω) ⟨K ^ 2, sq_nonneg K⟩ μ := by
      simpa only [hu, mul_one] using hsg.directional u
    apply GeneralUpper.scalar_even hs hK ((hiso.second_moment u).trans hu)
      (by decide : 0 < (2:ℕ)) (by norm_num)
    norm_num
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [h]
  have h := average hsg hiso.measurable (homogeneous (by decide : 0 < (3:ℕ)) hdir) hd
  simpa only [moment_three, show oddProduct 3 = 15 by norm_num [oddProduct]] using h

theorem higher (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1 ≤ K)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {k : ℕ} (hk : 0 < k) :
    Integrable (fun ω => form d (X ω)^(k+1)) μ ∧
    oddProduct (k+1) * (∫ ω, form d (X ω)^(k+1) ∂μ) ≤
      (2 * Real.exp (-((k:ℝ)+1)) * (2*((k:ℝ)+1)*K^2)^(k+1)) * moment d (k+1) := by
  apply average hsg hiso.measurable _ hd
  apply homogeneous (Nat.succ_pos _)
  intro u hu
  have hs : HasSubgaussianMGF (fun ω => u ⬝ᵥ X ω) ⟨K ^ 2, sq_nonneg K⟩ μ := by
    simpa only [hu, mul_one] using hsg.directional u
  have hp := zero_lt_one.trans_le hK
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have ht := GeneralUpper.tilted_moment hs hp ((hiso.second_moment u).trans hu)
    hk (le_refl ((k:ℝ)+1))
  rw [show (k:ℝ)+1-1 = k by ring, sub_self, zero_div, add_zero, mul_comm (2:ℝ) k,
    mul_assoc (k:ℝ) 2, mul_le_mul_iff_right₀ hk', div_le_iff₀ (by positivity)] at ht
  exact ht

theorem moment_bound {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {a D : ℝ} (ha : ∑ i, d i ≤ a)
    (hD : 0 ≤ D) (hmax : ∀ i, d i ≤ D) (k : ℕ) :
    moment d (k+1) ≤ a * ∏ i ∈ range k, (a + 2*D*(i+1:ℝ)) := by
  have ha0 : 0 ≤ a := (sum_nonneg fun i _ => hd i).trans ha
  induction k with
  | zero => simpa [moment_one] using ha
  | succ k ih =>
    rw [prod_range_succ, ← mul_assoc, mul_comm _ (a + _)]
    have hm0 : 0 ≤ moment d (k+1) := by
      rw [moment_succ]
      exact sum_nonneg fun i _ => term_nonneg hd k i
    apply (moment_step hd hmax k).trans
    exact mul_le_mul (add_le_add_left ha _) ih hm0 (by positivity)

end
end SingularValueBounds.KL.GaussianPower
