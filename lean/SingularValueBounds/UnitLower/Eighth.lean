import SingularValueBounds.QuadraticForms.ScalarMoments
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A fourth moment of the shift numerator

Two-coordinate polarization suffices here. In particular, no independence
of the coordinates is needed for the mixed eighth moment.
-/

namespace SubGaussian.UnitLower

open SingularValueBounds MeasureTheory Finset

private theorem cosh_eighth (x : ℝ) :
    1 + x^2/2 + 0.000082*x^8 ≤ Real.cosh x := by
  have hs := (Real.hasSum_cosh x).summable.sum_le_tsum
    (range 7) (fun n _ => by rw [pow_mul]; positivity)
  rw [← Real.cosh_eq_tsum] at hs
  norm_num [sum_range_succ, Nat.factorial] at hs
  linarith only [hs, mul_nonneg (by positivity : 0 ≤ x^4) (sq_nonneg (x^4-4460)),
    mul_nonneg (by positivity : 0 ≤ x^6) (sq_nonneg (x^2-70)),
    show 0 ≤ x^4 by positivity, show 0 ≤ x^6 by positivity, show 0 ≤ x^8 by positivity]

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ}
  (hsg : SubGaussianMGF μ X 1) (hiso : CentredIsotropic μ X)

include hsg hiso

omit [DecidableEq ι] in
private theorem scalar_eighth (u : ι → ℝ) (t : ℝ) (ht : t^2*(u ⬝ᵥ u) = 8) :
    t^8 * (∫ ω, (u ⬝ᵥ X ω)^8 ∂μ) ≤ 150 * 8^4 := by
  let Y := fun ω => u ⬝ᵥ X ω
  have hi := hiso.square_integrable u
  have hi' := hsg.directional_integrable_pow u 8
  have hcosh := scalar_cosh_integrable (hsg.integrable_exp u) t
  have hc : (∫ ω, Real.cosh (t * Y ω) ∂μ) ≤ Real.exp 4 := by
    simp_rw [Real.cosh_eq, ← neg_mul]
    rw [integral_div, integral_add (hsg.integrable_exp u t) (hsg.integrable_exp u (-t))]
    have h₁ := hsg.mgf_bound u t
    have h₂ := hsg.mgf_bound u (-t)
    norm_num [ht] at h₁ h₂
    simp only [neg_mul]
    linarith
  have h₁ := hi.const_mul (t^2/2)
  have h₂ := hi'.const_mul (0.000082*t^8)
  have hp := integral_mono (((integrable_const (1 : ℝ)).add h₁).add h₂) hcosh
    (fun ω => by
      simp only [Pi.add_apply]
      linarith only [cosh_eighth (t * (u ⬝ᵥ X ω))])
  rw [integral_add' ((integrable_const (1 : ℝ)).add h₁) h₂,
    integral_add' (integrable_const _) h₁, integral_const_mul, integral_const_mul,
    hiso.second_moment] at hp
  norm_num at hp
  have he : Real.exp 4 ≤ 55 := by
    rw [show (4 : ℝ) = (4 : ℕ)*1 by norm_num, Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _).trans ?_
    norm_num
  unfold Y at hc
  linarith only [ht, hp, hc, he]

omit hiso [IsProbabilityMeasure μ] in
private theorem fourth_mem (i : ι) : MemLp (fun ω => X ω i ^ 4) 2 μ := by
  have hi (n : ℕ) : Integrable (fun ω => X ω i ^ n) μ := by
    simpa [single_dotProduct] using hsg.directional_integrable_pow (Pi.single i 1) n
  rw [memLp_two_iff_integrable_sq (hi 4).aestronglyMeasurable]
  simpa only [← pow_mul] using hi 8

private theorem mixed_eighth (i j : ι) :
    (∫ ω, X ω i^4 * X ω j^4 ∂μ) ≤ 150/8 + if i=j then 1050/8 else 0 := by
  let e := fun i : ι => (Pi.single i (1 : ℝ) : ι → ℝ)
  have hdot (i j : ι) : e i ⬝ᵥ e j = if i=j then 1 else 0 := by
    simp [e, Pi.single_apply, eq_comm]
  by_cases hij : i = j
  · subst j
    have hs := scalar_eighth hsg hiso (e i) (Real.sqrt 8) (by
      rw [Real.sq_sqrt (by norm_num), hdot]; simp)
    rw [show (8 : ℕ) = 2*4 from rfl, pow_mul, Real.sq_sqrt (by norm_num)] at hs
    simp only [e, single_dotProduct, one_mul, if_true, ← pow_add] at hs ⊢
    linarith
  rw [if_neg hij]
  have hp := scalar_eighth hsg hiso (e i + e j) 2 (by
    norm_num [add_dotProduct, dotProduct_add, hdot, hij, Ne.symm hij])
  have hm := scalar_eighth hsg hiso (e i - e j) 2 (by
    norm_num [sub_dotProduct, dotProduct_sub, hdot, hij, Ne.symm hij])
  have hi := ((fourth_mem hsg i).integrable_mul (fourth_mem hsg j)).const_mul 256
  have hi₁ := hsg.directional_integrable_pow (e i + e j) 8
  have hi₂ := hsg.directional_integrable_pow (e i - e j) 8
  have hc := integral_mono hi (hi₁.add hi₂) (fun ω => by
    simp only [Pi.add_apply, Pi.mul_apply, e, add_dotProduct, sub_dotProduct,
      single_dotProduct, one_mul]
    linarith only [sq_nonneg (X ω i^4-X ω j^4),
      sq_nonneg (X ω i * X ω j * (X ω i^2-X ω j^2))])
  rw [integral_const_mul, integral_add' hi₁ hi₂] at hc
  simp only [Pi.mul_apply] at hc
  linarith only [hc, hp, hm]

/-- Bound the eighth moment of the weighted Euclidean norm of a row. -/
theorem numerator_fourth (p : ι → ℝ) (hp : ∑ i, p i^2 = 1) :
    let U := fun ω => ∑ i, p i^2 * X ω i^2
    MemLp (fun ω => U ω ^ 2) 2 μ ∧
    (∫ ω, (U ω ^ 2)^2 ∂μ) ≤ 150/8 + 1050/8 * ∑ i, p i^4 := by
  intro U
  let W := fun ω => ∑ i, p i^2 * X ω i^4
  have hw : MemLp W 2 μ :=
    memLp_finsetSum univ (fun i _ => (fourth_mem hsg i).const_mul (p i^2))
  have hpoint (ω : Ω) : U ω ^ 2 ≤ W ω := by
    have h := sum_mul_sq_le_sq_mul_sq univ p (fun i => p i * X ω i^2)
    rw [hp, one_mul] at h
    simp only [mul_pow, ← pow_mul, ← mul_assoc] at h
    simpa only [U, W, sq, show ∀ a : ℝ, a^4 = a*a*(a*a) by intro a; ring] using h
  have hmeas : Measurable U := by
    have hm := hiso.measurable
    unfold U
    fun_prop
  have hu : MemLp (fun ω => U ω ^ 2) 2 μ := hw.mono' (hmeas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ (fun ω => by simpa [Real.norm_eq_abs] using hpoint ω))
  refine ⟨hu, (integral_mono hu.integrable_sq hw.integrable_sq
    (fun ω => pow_le_pow_left₀ (sq_nonneg _) (hpoint ω) 2)).trans ?_⟩
  have heq (ω : Ω) : W ω ^ 2 =
      ∑ i, ∑ j, p i^2 * p j^2 * (X ω i^4 * X ω j^4) := by
    unfold W
    rw [sq, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hi (i j : ι) : Integrable (fun ω => p i^2 * p j^2 * (X ω i^4 * X ω j^4)) μ :=
    ((fourth_mem hsg i).integrable_mul (fourth_mem hsg j)).const_mul _
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul]
  calc
    _ ≤ ∑ i, ∑ j, p i^2 * p j^2 * (150/8 + if i=j then 1050/8 else 0) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (mixed_eighth hsg hiso i j) (by positivity)
    _ = _ := by
      simp_rw [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true,
        ← sum_mul, ← mul_sum, hp, mul_one]
      simp_rw [← pow_add, hp]
      ring

end SubGaussian.UnitLower
