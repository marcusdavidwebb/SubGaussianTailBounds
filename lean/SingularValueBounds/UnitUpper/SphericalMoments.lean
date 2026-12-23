import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import SingularValueBounds.UnitUpper.Directions
import SingularValueBounds.QuadraticForms.GaussianComparison

/-! # The first two spherical moments and their comparison -/

namespace SubGaussian.UpperTails

section AbelL

/-- Normalised spherical average at the parameter g. -/
noncomputable def abelL {m n : ℕ} (g : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  let ρ := √((n : ℝ) / m)
  let β := ρ * g / (1 + ρ * g)
  (1 - β) ^ ((m : ℝ) / 2) * spherical (directionLaw n) β A

end AbelL

section RowFactor

open MeasureTheory ProbabilityTheory NLAlib Real
open scoped Matrix RealInnerProductSpace

variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a : Ω → Fin n → ℝ} {β : ℝ}

/-- The normalised one-row exponential moment in a fixed direction. -/
noncomputable def rowFactor (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(1 - β) * ∫ ω, Real.exp (β * (v.ofLp ⬝ᵥ a ω) ^ 2 / 2) ∂μ

lemma row_weight (a : Fin n → ℝ) (β : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    sphericalWeight β (Matrix.replicateRow (Fin 1) a) v =
      Real.exp (β * (v.ofLp ⬝ᵥ a) ^ 2 / 2) := by
  simp [sphericalWeight, EuclideanSpace.norm_toLp_sq_eq_sum_sq, Matrix.mulVec,
    dotProduct_comm a v.ofLp]

variable [IsProbabilityMeasure μ]

theorem row_factor_bounds (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    0.9 ≤ rowFactor μ a β v ∧ rowFactor μ a β v ≤ 1 := by
  let X (ω : Ω) := v.ofLp ⬝ᵥ a ω
  have hx : HasSubgaussianMGF X 1 μ := by
    have hnorm : ‖WithLp.toLp 2 v.ofLp‖₊ = 1 := by
      rw [← NNReal.coe_eq_one, coe_nnnorm, WithLp.toLp_ofLp, hv]
    simpa only [RCLike.re_to_real, hnorm, one_pow, mul_one] using hsg.hasSubgaussianMGF v.ofLp
  have hhalf : 2 * (β / 2) * ((1 : NNReal) : ℝ) = β := by rw [NNReal.coe_one]; ring
  have ht := hhalf.trans_lt (show β < 1 by linarith)
  have hp : 0 < 1 - β := by linarith
  have hsecond : (∫ ω, X ω ^ 2 ∂μ) = 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, WithLp.toLp_ofLp, hv, one_pow]
      using hiso.integral_norm_dotProduct_sq v.ofLp
  have hm : MemLp X 2 μ := by simpa using hx.memLp 2
  have hj : Real.exp (β / 2) ≤ ∫ ω, Real.exp (β / 2 * X ω ^ 2) ∂μ := by
    have hlin : Integrable (fun ω => β / 2 * X ω ^ 2) μ := hm.integrable_sq.const_mul _
    have hi := ((hlin.sub (integrable_const (β / 2))).add (integrable_const 1)).const_mul
      (Real.exp (β / 2))
    have h := integral_mono hi (hx.integrable_exp_mul_sq ht) (fun ω => by
      change Real.exp (β / 2) * (β / 2 * X ω ^ 2 - β / 2 + 1) ≤ Real.exp _
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, add_sub_cancel])
    simp only [Pi.add_apply, Pi.sub_apply] at h
    rw [integral_const_mul, integral_add (f := fun ω => β / 2 * X ω ^ 2 - β / 2)
      (hlin.sub (integrable_const _)) (integrable_const _),
      integral_sub hlin (integrable_const _), integral_const_mul, hsecond] at h
    simpa using h
  unfold rowFactor
  simp_rw [← div_mul_eq_mul_div]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (Real.sqrt_nonneg _))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hp.le, sq (Real.exp _), ← Real.exp_add, add_halves]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hβ) hp.le)
    linarith only [pow_le_pow_left₀ hβ hβ' 2, pow_le_pow_left₀ hβ hβ' 3]
  · have hu := hx.integral_exp_mul_sq_le (by positivity) ht
    rw [hhalf] at hu
    refine (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)).trans_eq ?_
    exact mul_one_div_cancel (Real.sqrt_pos.mpr hp).ne'

theorem row_factor_average [Nonempty (Fin n)] (hsg : IsSubgaussianVector a 1 μ)
    (hβ : 0 ≤ β) (hβ' : β < 1) :
    Integrable (rowFactor μ a β) (directionLaw n) ∧
    Integrable (fun ω => spherical (directionLaw n) β (Matrix.replicateRow (Fin 1) (a ω))) μ ∧
    (∫ v, rowFactor μ a β v ∂directionLaw n) =
      √(1-β) * ∫ ω, spherical (directionLaw n) β (Matrix.replicateRow (Fin 1) (a ω)) ∂μ := by
  obtain ⟨hi, hv, he⟩ := integral_spherical_swap
    (A := fun ω => Matrix.replicateRow (Fin 1) (a ω)) iIndepFun.of_subsingleton
    (fun _ => hsg) directionLaw_unit hβ hβ'
  simp_rw [row_weight] at hv he
  refine ⟨hv.const_mul _, hi, ?_⟩
  rw [he]
  exact integral_const_mul _ _

/-- Independence turns the spherical expectation into an integral of a
product. The factors may depend on the row index. -/
theorem row_factor_product [Nonempty (Fin n)] {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ) (hβ : 0 ≤ β) (hβ' : β < 1) :
    let F := fun v => ∏ i, rowFactor μ (fun ω => A ω i) β v
    Integrable F (directionLaw n) ∧
    (∫ ω, (1-β)^((m:ℝ)/2) * spherical (directionLaw n) β (A ω) ∂μ) =
      ∫ v, F v ∂directionLaw n := by
  intro F
  obtain ⟨_, hv, he⟩ := integral_spherical_swap hi hsg directionLaw_unit hβ hβ'
  have hp : 0 ≤ 1 - β := by linarith
  have hid (v : EuclideanSpace ℝ (Fin n)) :
      F v = (1-β)^((m:ℝ)/2) * ∫ ω, sphericalWeight β (A ω) v ∂μ := by
    unfold F rowFactor
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp, show 1/2 * (m:ℝ) = m/2 by ring]
    let f (_ : Fin m) (x : Fin n → ℝ) := Real.exp (β * (v.ofLp ⬝ᵥ x) ^ 2 / 2)
    have hm (i : Fin m) : Measurable (f i) := by unfold f dotProduct; fun_prop
    rw [← hi.integral_fun_prod_comp (f := f) (fun i => (hsg i).aemeasurable)
      (fun i => (hm i).aestronglyMeasurable)]
    simp only [f, ← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum, sphericalWeight,
      EuclideanSpace.norm_toLp_sq_eq_sum_sq, Matrix.mulVec, dotProduct_comm v.ofLp]
  rw [show F = _ from funext hid]
  refine ⟨hv.const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul, he]

end RowFactor

section SphericalSeries

open MeasureTheory Finset Real
open scoped RealInnerProductSpace

/-- Coefficients of the power series of (1 − x)⁻ᵃ. -/
lemma multichoose_succ (a : ℝ) (k : ℕ) :
    Ring.multichoose a (k+1) = Ring.multichoose a k * ((a + k) / (k+1)) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a (k+1)
  rw [ascPochhammer_succ_right, Polynomial.smeval_mul,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.smeval_add,
    Polynomial.smeval_X, Polynomial.smeval_natCast, Nat.factorial_succ] at h
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show (k.factorial:ℝ) ≠ 0 by positivity)
  linarith only [h]

lemma multichoose_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ Ring.multichoose a k := by
  induction k with
  | zero => simp
  | succ k ih => rw [multichoose_succ]; positivity

lemma negative_binomial (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun k => Ring.multichoose a k * x^k) ((1-x)^(-a)) := by
  have hx₀ : x ∈ Metric.eball (0:ℝ) 1 := by
    simpa only [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one,
      norm_of_nonneg hx] using hx'
  have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum_sub hx₀
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    ← Ring.multichoose_eq, one_div, rpow_neg (sub_nonneg.mpr hx'.le)] using h

variable {m n : ℕ} {g : ℝ}

private lemma direction_coefficient (hn : 1 ≤ n) (hnm : n ≤ m) (k : ℕ) :
    Ring.multichoose ((m:ℝ)/2) k * ((n:ℝ)/m)^k *
      (∏ i ∈ range k, ((2*(i:ℝ)+1) / (n + 2*(i:ℝ)))) ≤ Ring.multichoose (1/2:ℝ) k := by
  have hm := hn.trans hnm
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((m:ℝ)/2 + k)/(k+1) * (n/m:ℝ) * ((2*(k:ℝ)+1)/(n+2*(k:ℝ))) ≤
        (1/2+(k:ℝ))/(k+1) := by
      have h : (n:ℝ) ≤ m := by exact_mod_cast hnm
      field_simp
      linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k),
        mul_le_mul_of_nonneg_right h (sq_nonneg (k:ℝ))]
    rw [multichoose_succ, multichoose_succ (1/2:ℝ), pow_succ, prod_range_succ]
    refine le_trans ?_ (mul_le_mul ih hstep (by positivity) (multichoose_nonneg (by norm_num) _))
    exact le_of_eq (by ring)

/-- The singularity is uniformly separated from the unit sphere for g < 1. -/
lemma correlation_range (hn : 1 ≤ n) (hnm : n ≤ m) (g : ℝ)
    {v w : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (√((n:ℝ)/m)*g)^2 * ⟪v,w⟫^2 ≤ g^2 := by
  have hm := hn.trans hnm
  have hc : |⟪v,w⟫| ≤ 1 := by
    simpa [hv, hw, norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) v w
  have hc₂ := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs, one_pow] at hc₂
  rw [mul_pow, sq_sqrt (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) hc₂).trans
    (mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (by positivity)).mpr (by exact_mod_cast hnm)))

/-- Integrating term by term on the sphere reduces the second moment
to the series of (1 − g²) to the power −1/2. -/
theorem direction_second (hn : 1 ≤ n) (hnm : n ≤ m) (hg : 0 < g) (hg' : g < 1)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    (∫ w, (1 - (√((n:ℝ)/m) * g)^2 * ⟪v,w⟫^2)^(-(m:ℝ)/2) ∂directionLaw n) ≤
      (1-g^2)^(-(1:ℝ)/2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let a := (m:ℝ)/2
  let x := fun w : EuclideanSpace ℝ (Fin n) => (√((n:ℝ)/m)*g)^2 * ⟪v,w⟫^2
  let F := fun k (w : EuclideanSpace ℝ (Fin n)) => Ring.multichoose a k * x w ^ k
  have hg₂ : g^2 < 1 := pow_lt_one₀ hg.le hg' (by decide)
  have hx (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ x w := by unfold x; positivity
  have hsum := negative_binomial a (sq_nonneg g) hg₂
  have hseries : HasSum (fun k => ∫ w, F k w ∂directionLaw n)
      (∫ w, (1 - x w)^(-a) ∂directionLaw n) := by
    refine hasSum_integral_of_dominated_convergence
      (fun k _ => Ring.multichoose a k * (g^2)^k)
      (fun k => by unfold F x; fun_prop) ?_ (ae_of_all _ fun _ => hsum.summable)
      (integrable_const _) ?_
    · intro k
      filter_upwards [directionLaw_unit] with w hw
      have hc : 0 ≤ Ring.multichoose a k := multichoose_nonneg (by unfold a; positivity) _
      rw [norm_of_nonneg (show 0 ≤ F k w from mul_nonneg hc (pow_nonneg (hx w) _))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hx w) (correlation_range hn hnm g hv hw) _) hc
    · filter_upwards [directionLaw_unit] with w hw
      exact negative_binomial a (hx w) ((correlation_range hn hnm g hv hw).trans_lt hg₂)
  rw [neg_div, neg_div]
  refine hasSum_le (fun k => ?_) hseries (negative_binomial (1/2) (sq_nonneg g) hg₂)
  have he (w : EuclideanSpace ℝ (Fin n)) :
      F k w = (Ring.multichoose a k * ((n:ℝ)/m)^k * (g^2)^k) * ⟪v,w⟫^(2*k) := by
    unfold F x
    rw [mul_pow _ g, sq_sqrt (by positivity), pow_mul, mul_pow, mul_pow]
    ring
  simp_rw [he]
  rw [integral_const_mul, direction_moment, hv, one_pow, one_pow, one_mul,
    mul_right_comm _ ((g^2)^k)]
  exact mul_le_mul_of_nonneg_right (direction_coefficient hn hnm k) (by positivity)

end SphericalSeries

section PairMGF

open MeasureTheory ProbabilityTheory NLAlib SingularValueBounds
open scoped Matrix RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}

/-- A diagonal quadratic exponential bound, applied on the law of X to
allow almost everywhere measurable random vectors. -/
lemma diagonal_exp [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {X : Ω → ι → ℝ} (h : IsSubgaussianVector X 1 μ)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) {β : ℝ} (hβ : 0 ≤ β) (hf : ∀ i, 0 < 1 - β * b i) :
    Integrable (fun ω => Real.exp (β / 2 * ∑ i, b i * (X ω i) ^ 2)) μ ∧
    (∫ ω, Real.exp (β / 2 * ∑ i, b i * (X ω i) ^ 2) ∂μ) ≤ ∏ i, (√(1 - β * b i))⁻¹ := by
  have hlaw : HasLaw X (μ.map X) μ := ⟨h.aemeasurable, rfl⟩
  have := Measure.isProbabilityMeasure_map h.aemeasurable
  have hs := hlaw.isSubgaussianVector_iff.mp h
  have hmgf : SubGaussianMGF (μ.map X) id 1 := by
    constructor
    · intro u t
      simpa only [RCLike.re_to_real] using (hs.hasSubgaussianMGF u).integrable_exp_mul t
    · intro u t
      simpa only [mgf, RCLike.re_to_real, one_mul, one_pow, mul_one, NNReal.coe_pow,
        coe_nnnorm, EuclideanSpace.norm_toLp_sq_eq_re_star_dotProduct, star_trivial,
        mul_comm] using (hs.hasSubgaussianMGF u).mgf_le t
  have he : 2 * (1 : ℝ) ^ 2 * (β / 2) = β := by ring
  obtain ⟨hint, hbound⟩ := diagonal_quadratic_exponential_bound hmgf measurable_id b hb
    (β / 2) (by positivity) (by rwa [he])
  rw [integral_map h.aemeasurable hint.aestronglyMeasurable, he] at hbound
  exact ⟨hint.comp_aemeasurable h.aemeasurable, hbound⟩

private noncomputable def coords (v w : EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ) (b : Bool) : ℝ :=
  (NormedSpace.normalize (if b then v + w else v - w)).ofLp ⬝ᵥ a

private lemma norm_normalize_le (v : EuclideanSpace ℝ (Fin n)) :
    ‖NormedSpace.normalize v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp [h]
  · exact (NormedSpace.norm_normalize h).le

/-- The sum and difference directions are orthogonal and normalization
sends a zero direction to zero. This includes parallel v and w. -/
private lemma subgaussian_coords {a : Ω → Fin n → ℝ} (ha : IsSubgaussianVector a 1 μ)
    {v w : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    IsSubgaussianVector (fun ω => coords v w (a ω)) 1 μ := by
  let p := NormedSpace.normalize (v + w)
  let q := NormedSpace.normalize (v - w)
  have ho : ⟪p, q⟫ = 0 := by
    unfold p q NormedSpace.normalize
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_comm w v, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hv, hw]
    ring
  refine ⟨fun u => ?_⟩
  let z := u true • p + u false • q
  have hz : ‖z‖ ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 := by
    unfold z
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho,
      EuclideanSpace.norm_toLp_sq_eq_sum_sq u, Fintype.sum_bool]
    have hmul (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ ≤ 1) :
        ‖r • x‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
    linarith only [hmul (u true) p (norm_normalize_le _), hmul (u false) q (norm_normalize_le _)]
  have hlin (y : Fin n → ℝ) : u ⬝ᵥ coords v w y = z.ofLp ⬝ᵥ y := by
    unfold z
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
      add_dotProduct, smul_dotProduct, smul_dotProduct]
    rw [dotProduct, Fintype.sum_bool]
    rfl
  simp_rw [hlin]
  apply (ha.hasSubgaussianMGF z.ofLp).mono
  rw [one_mul, one_mul, ← NNReal.coe_le_coe, NNReal.coe_pow, NNReal.coe_pow,
    coe_nnnorm, coe_nnnorm, WithLp.toLp_ofLp]
  exact hz

private lemma coords_sum (v w : EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ) :
    (∑ b : Bool, ‖(if b then v + w else v - w)‖ ^ 2 / 2 * (coords v w a b) ^ 2) =
      (a ⬝ᵥ v.ofLp) ^ 2 + (a ⬝ᵥ w.ofLp) ^ 2 := by
  have he (z : EuclideanSpace ℝ (Fin n)) : ‖z‖ ^ 2 / 2 *
      ((NormedSpace.normalize z).ofLp ⬝ᵥ a) ^ 2 = (z.ofLp ⬝ᵥ a) ^ 2 / 2 := by
    have hid := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y.ofLp ⬝ᵥ a)
      (NormedSpace.norm_smul_normalize z)
    simp only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul] at hid
    rw [← hid, mul_pow]
    ring
  simp only [Fintype.sum_bool, coords, he, if_true, Bool.false_eq_true, if_false,
    WithLp.ofLp_add, WithLp.ofLp_sub, add_dotProduct, sub_dotProduct,
    dotProduct_comm v.ofLp a, dotProduct_comm w.ofLp a]
  ring

variable [IsProbabilityMeasure μ] {A : Ω → Matrix (Fin m) (Fin n) ℝ}

private lemma pair_raw (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1/2)
    {v w : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Integrable (fun ω => sphericalWeight β (A ω) v * sphericalWeight β (A ω) w) μ ∧
    (∫ ω, sphericalWeight β (A ω) v * sphericalWeight β (A ω) w ∂μ) ≤
      ((√(1 - β * (1 + ⟪v, w⟫)))⁻¹ * (√(1 - β * (1 - ⟪v, w⟫)))⁻¹) ^ m := by
  let b (p : Fin m × Bool) := ‖(if p.2 then v + w else v - w)‖ ^ 2 / 2
  let Y (ω : Ω) (i : Fin m) := coords v w (A ω i)
  have hY : IsSubgaussianVector (fun ω => Function.uncurry (Y ω)) 1 μ := by
    apply IsSubgaussianVector.uncurry_of_iIndepFun
    · exact hi.comp (fun _ => coords v w)
        (fun _ => measurable_pi_lambda _ fun _ => by unfold coords dotProduct; fun_prop)
    · exact fun i => subgaussian_coords (hsg i) hv hw
  have hplus : ‖v + w‖ ^ 2 / 2 = 1 + ⟪v, w⟫ := by rw [norm_add_sq_real, hv, hw]; ring
  have hminus : ‖v - w‖ ^ 2 / 2 = 1 - ⟪v, w⟫ := by rw [norm_sub_sq_real, hv, hw]; ring
  have hb (p : Fin m × Bool) : 0 < 1 - β * b p := by
    have hinner : |⟪v, w⟫| ≤ 1 := by
      simpa [hv, hw, Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) v w
    have hb' : b p ≤ 2 := by
      unfold b
      split <;> linarith only [hplus, hminus, (abs_le.mp hinner).1, (abs_le.mp hinner).2]
    linarith only [mul_le_mul_of_nonneg_left hb' hβ, hβ']
  have h := diagonal_exp hY b (fun _ => by unfold b; positivity) hβ hb
  have he (ω : Ω) : Real.exp (β / 2 * ∑ i, b i * (Function.uncurry (Y ω) i) ^ 2) =
      sphericalWeight β (A ω) v * sphericalWeight β (A ω) w := by
    simp only [Fintype.sum_prod_type, b, Y, Function.uncurry_apply_pair, coords_sum,
      Finset.sum_add_distrib, sphericalWeight, ← Real.exp_add,
      EuclideanSpace.norm_toLp_sq_eq_sum_sq, Matrix.mulVec]
    congr 1
    ring
  simp_rw [he] at h
  simpa only [Fintype.prod_prod_type, Fintype.prod_bool, b, if_true, Bool.false_eq_true,
    if_false, hplus, hminus, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

private lemma pair_normalization (m : ℕ) {a c : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hc : |c| ≤ 1) :
    let β := a / (1 + a)
    ((1 - β) ^ ((m : ℝ) / 2)) ^ 2 *
      ((√(1 - β * (1 + c)))⁻¹ * (√(1 - β * (1 - c)))⁻¹) ^ m =
      (1 - a ^ 2 * c ^ 2) ^ (-(m : ℝ) / 2) := by
  intro β
  have hβ : 0 ≤ β := by unfold β; positivity
  have hβ' : β < 1/2 := by
    unfold β
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hp : 0 < 1 - β := by linarith
  have hplus : 0 ≤ 1 - β * (1 + c) := by nlinarith [(abs_le.mp hc).2]
  have hd : 0 ≤ 1 - a ^ 2 * c ^ 2 := sub_nonneg.mpr <|
    mul_le_one₀ (pow_le_one₀ ha ha'.le) (sq_nonneg _) (by simpa using pow_le_one₀ (abs_nonneg c) hc (n := 2))
  have he : (1 - β * (1 + c)) * (1 - β * (1 - c)) =
      (1 - β) ^ 2 * (1 - a ^ 2 * c ^ 2) := by
    unfold β
    field_simp
    ring
  rw [← mul_inv, ← Real.sqrt_mul hplus, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le,
    sq ((1 - β) ^ ((m : ℝ) / 2)), ← Real.rpow_add hp, add_halves, Real.rpow_natCast,
    ← mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul,
    inv_pow, neg_div, Real.rpow_neg hd, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hd]
  ring_nf

/-- The two-direction Gaussian comparison for the second spherical moment. -/
theorem pair_mgf (hn : 1 ≤ n) (hnm : n ≤ m)
    (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    {g : ℝ} (hg : 0 < g) (hg' : g < 1)
    (v w : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    let ρ := √((n : ℝ) / m)
    let β := ρ * g / (1 + ρ * g)
    let F := fun (v : EuclideanSpace ℝ (Fin n)) ω =>
      (1 - β) ^ ((m : ℝ) / 2) * sphericalWeight β (A ω) v
    Integrable (fun ω => F v ω * F w ω) μ ∧
      (∫ ω, F v ω * F w ω ∂μ) ≤ (1 - (ρ * g) ^ 2 * ⟪v, w⟫ ^ 2) ^ (-(m : ℝ) / 2) := by
  intro ρ β F
  have hm := hn.trans hnm
  have hρ : ρ ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hnm))
  have ha : 0 ≤ ρ * g := by unfold ρ; positivity
  have ha' : ρ * g < 1 := (mul_le_of_le_one_left hg.le hρ).trans_lt hg'
  have hβ : 0 ≤ β := by unfold β; positivity
  have hβ' : β < 1/2 := by
    unfold β
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hc : |⟪v, w⟫| ≤ 1 := by
    simpa [hv, hw, Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) v w
  obtain ⟨hint, hbound⟩ := pair_raw hi hsg hβ hβ' hv hw
  have he (ω : Ω) : F v ω * F w ω = ((1 - β) ^ ((m : ℝ) / 2)) ^ 2 *
      (sphericalWeight β (A ω) v * sphericalWeight β (A ω) w) := by
    unfold F
    ring
  simp_rw [he]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)).trans_eq (pair_normalization m ha ha' hc)

end PairMGF

section RowSeries

open MeasureTheory Real Finset
open scoped RealInnerProductSpace

variable {n : ℕ} {β : ℝ}

private lemma twice_shift (k : ℕ) :
    ((k : ℝ) + 2) * (k + 1) * Ring.multichoose (1/2 : ℝ) (k + 2) =
      3/4 * Ring.multichoose (5/2 : ℝ) k := by
  induction k with
  | zero => norm_num [show 2 = 0 + 1 + 1 from rfl, multichoose_succ]
  | succ k ih =>
    rw [show k.succ + 2 = k + 2 + 1 by omega, multichoose_succ,
      multichoose_succ (5/2 : ℝ), ← mul_assoc (3/4), ← ih]
    push_cast
    field_simp
    ring

private lemma series_corrected (n : ℕ) (hβ : 0 ≤ β) (hβ' : β < 1) :
    HasSum (fun k : ℕ => (1 - k * ((k : ℝ) - 1) / n) *
      Ring.multichoose (1/2 : ℝ) k * β ^ k)
      ((1-β)^(-(1/2 : ℝ)) - 3/4 * β ^ 2 * (1-β)^(-(5/2 : ℝ)) / n) := by
  have hd : HasSum (fun k : ℕ => k * ((k : ℝ) - 1) * Ring.multichoose (1/2 : ℝ) k * β ^ k)
      (3/4 * β ^ 2 * (1-β)^(-(5/2 : ℝ))) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.cast_zero, Nat.cast_one,
      sub_self, mul_zero, zero_mul, add_zero, sub_zero]
    convert! (negative_binomial (5/2) hβ hβ').mul_left (3/4 * β ^ 2) using 1
    funext k
    rw [Nat.cast_add, Nat.cast_ofNat, show (k : ℝ) + 2 - 1 = k + 1 by ring,
      twice_shift, pow_add]
    ring
  convert! (negative_binomial (1/2) hβ hβ').sub (hd.div_const n) using 1
  funext k
  ring

private lemma correction_product (hn : 1 ≤ n) (k : ℕ) :
    1 - k * ((k : ℝ) - 1) / n ≤ ∏ i ∈ range k, ((n : ℝ) / (n + 2*(i : ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    push_cast
    field_simp
    nlinarith only [sq_nonneg (k : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3]

/-- The coefficients in the exponential series after averaging over the sphere. -/
noncomputable def radialCoeff (n : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  (β / 2) ^ k / k.factorial * ∏ i ∈ range k, ((2*(i : ℝ) + 1) / (n + 2*(i : ℝ)))

private lemma radialCoeff_eq (hn : 1 ≤ n) (β : ℝ) (k : ℕ) :
    radialCoeff n β k * (n : ℝ) ^ k =
      (∏ i ∈ range k, ((n : ℝ) / (n + 2*(i : ℝ)))) * Ring.multichoose (1/2 : ℝ) k * β ^ k := by
  unfold radialCoeff
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ, prod_range_succ, pow_succ, prod_range_succ,
      multichoose_succ, pow_succ]
    push_cast
    convert! congrArg (· * (β * n * (2*(k : ℝ) + 1) / (2 * (k+1) * (n + 2*(k : ℝ))))) ih using 1
    all_goals field_simp <;> ring

theorem radial_series_lower (hn : 1 ≤ n) (hβ : 0 ≤ β) (hβ' : β < 1) {I : ℝ}
    (hI : ∀ K : ℕ, ∑ k ∈ range K, radialCoeff n β k * (n : ℝ)^k ≤ I) :
    1 - 3/(4*n) * (β/(1-β))^2 ≤ √(1-β) * I := by
  have h := series_corrected n hβ hβ'
  have hb : (1-β)^(-(1/2 : ℝ)) - 3/4 * β ^ 2 * (1-β)^(-(5/2 : ℝ)) / n ≤ I := by
    refine le_of_tendsto h.tendsto_sum_nat (Filter.Eventually.of_forall fun K => ?_)
    refine le_trans (sum_le_sum fun k _ => ?_) (hI K)
    rw [radialCoeff_eq hn]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (correction_product hn k) (multichoose_nonneg (by norm_num) _)) (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
  have hp : 0 < 1 - β := by linarith
  rw [Real.sqrt_eq_rpow, mul_sub, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero,
    ← mul_div_assoc, mul_left_comm _ (3/4 * β ^ 2), ← Real.rpow_add hp,
    show 1/2 + -(5/2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hp.le, Real.rpow_natCast]
  field_simp

theorem radial_partial_lower [Nonempty (Fin n)] (hβ : 0 ≤ β)
    (a : EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    (∑ k ∈ range K, radialCoeff n β k * (‖a‖^2)^k) ≤
      ∫ v, Real.exp (β * ⟪a, v⟫^2 / 2) ∂directionLaw n := by
  let t (v : EuclideanSpace ℝ (Fin n)) := β * ⟪a, v⟫^2 / 2
  have ht (v) : 0 ≤ t v := by unfold t; positivity
  have hbound (v) (hv : ‖v‖ = 1) : t v ≤ β * ‖a‖ ^ 2 / 2 := by
    have h := abs_real_inner_le_norm a v
    rw [hv, mul_one] at h
    unfold t
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((le_abs_self ‖a‖).trans' h)) hβ)
      (by norm_num)
  have hint (k : ℕ) : Integrable (fun v => (t v) ^ k / k.factorial) (directionLaw n) := by
    apply Integrable.div_const
    refine Integrable.of_bound (by unfold t; fun_prop) ((β * ‖a‖ ^ 2 / 2)^k) ?_
    filter_upwards [directionLaw_unit] with v hv
    rw [Real.norm_of_nonneg (pow_nonneg (ht v) _)]
    exact pow_le_pow_left₀ (ht v) (hbound v hv) _
  have he : Integrable (fun v => Real.exp (t v)) (directionLaw n) := by
    refine Integrable.of_bound (by unfold t; fun_prop) (Real.exp (β * ‖a‖ ^ 2 / 2)) ?_
    filter_upwards [directionLaw_unit] with v hv
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact hbound v hv
  refine le_trans (le_of_eq ?_) (integral_mono (integrable_finsetSum (range K)
    (fun k _ => hint k)) he (fun v => Real.sum_le_exp_of_nonneg (ht v) K))
  rw [integral_finsetSum _ (fun k _ => hint k)]
  refine sum_congr rfl fun k _ => ?_
  have hid (v) : t v ^ k / k.factorial = ((β / 2) ^ k / k.factorial) * ⟪a, v⟫^(2*k) := by
    unfold t
    rw [pow_mul, ← div_mul_eq_mul_div, mul_pow]
    ring
  simp_rw [hid]
  rw [integral_const_mul, direction_moment, radialCoeff]
  ring

end RowSeries

section SphericalMean

open MeasureTheory ProbabilityTheory NLAlib Real Finset
open scoped Matrix RealInnerProductSpace

variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Fin n → ℝ} {β : ℝ}

/-- Averaging the row factor over directions. In each Taylor term use the
tangent to the kth power of the squared norm at its mean n. -/
theorem mean_row_factor (hn : 1 ≤ n) (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hβ : 0 ≤ β) (hβ' : β < 1) :
    1 - 3 / (4 * n) * (β / (1 - β)) ^ 2 ≤ ∫ v, rowFactor μ a β v ∂directionLaw n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨_, hi, he⟩ := row_factor_average hsg hβ hβ'
  rw [he]
  refine radial_series_lower hn hβ hβ' fun K => ?_
  let Z (ω : Ω) := ‖WithLp.toLp 2 (a ω)‖ ^ 2
  have hz : Integrable Z μ := by
    simpa only [Matrix.one_mulVec] using
      hiso.integrable_norm_mulVec_sq (1 : Matrix (Fin n) (Fin n) ℝ)
  have hmean : (∫ ω, Z ω ∂μ) = n := by
    simpa only [Fintype.card_fin] using hiso.integral_norm_sq
  let f (k : ℕ) (ω : Ω) := radialCoeff n β k * (n : ℝ)^k *
    (1 + k * (Z ω / n - 1))
  have hint (k : ℕ) : Integrable (f k) μ :=
    ((integrable_const 1).fun_add (((hz.div_const n).sub (integrable_const 1)).const_mul _)).const_mul _
  have hfi (k : ℕ) : (∫ ω, f k ω ∂μ) = radialCoeff n β k * (n : ℝ)^k := by
    unfold f
    have ht : Integrable (fun ω => Z ω / n - 1) μ := (hz.div_const n).sub (integrable_const _)
    rw [integral_const_mul, integral_add (integrable_const _) (ht.const_mul _),
      integral_const_mul, integral_sub (hz.div_const _) (integrable_const _), integral_div, hmean,
      div_self (by positivity)]
    simp
  simp_rw [← hfi]
  rw [← integral_finsetSum _ (fun k _ => hint k)]
  refine integral_mono (integrable_finsetSum _ (fun k _ => hint k)) hi fun ω => ?_
  have h := radial_partial_lower hβ (WithLp.toLp 2 (a ω)) K
  have heq (v : EuclideanSpace ℝ (Fin n)) :
      ⟪WithLp.toLp 2 (a ω), v⟫ = v.ofLp ⬝ᵥ a ω := by
    rw [← WithLp.toLp_ofLp 2 v, EuclideanSpace.inner_toLp_toLp, star_trivial, WithLp.toLp_ofLp]
  simp_rw [heq] at h
  simp_rw [spherical, row_weight]
  refine le_trans (sum_le_sum fun k _ => ?_) h
  have hc : 0 ≤ radialCoeff n β k := by
    unfold radialCoeff
    exact mul_nonneg (by positivity) (prod_nonneg fun i _ => by positivity)
  have hZ : 0 ≤ Z ω / (n : ℝ) := by unfold Z; positivity
  have hpow := one_add_mul_le_pow (show -2 ≤ Z ω / n - 1 by linarith) k
  rw [add_sub_cancel] at hpow
  refine (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc (by positivity))).trans_eq ?_
  rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]

/-- Exponentiated form of the logarithm estimate on the row factors. -/
theorem row_factor_exp_bound {z : ℝ} (hz : 0.9 ≤ z) (hz' : z ≤ 1) :
    Real.exp (-(16/15) * (1-z)) ≤ z := by
  let t := 16/15 * (1-z)
  have ht : 0 ≤ t := by unfold t; linarith
  rw [neg_mul, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg ht)
    (show 0 ≤ z by linarith))
  linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg (1-z)),
    mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hz'), hz']

/-- First spherical moment bound for independent row laws. -/
theorem spherical_mean {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    {g : ℝ} (hg : 0 < g) (hg' : g < 1) :
    let ρ := √((n : ℝ) / m)
    let β := ρ * g / (1 + ρ * g)
    let L := fun ω => (1-β)^((m:ℝ)/2) * spherical (directionLaw n) β (A ω)
    Real.exp (-0.8 * g^2) ≤ ∫ ω, L ω ∂μ := by
  intro ρ β L
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm := hn.trans hnm
  have hρ : ρ ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hnm))
  have hβ : 0 ≤ β := by unfold β ρ; positivity
  have hβ' : β ≤ 1/2 := by
    unfold β
    rw [div_le_iff₀ (by unfold ρ; positivity)]
    linarith only [mul_le_of_le_one_left hg.le hρ, hg']
  have hb : β < 1 := by linarith
  let φ (i : Fin m) := rowFactor μ (fun ω => A ω i) β
  let d (i : Fin m) (v : EuclideanSpace ℝ (Fin n)) := 16/15 * (1 - φ i v)
  have hd (i : Fin m) : Integrable (d i) (directionLaw n) :=
    ((integrable_const 1).sub (row_factor_average (hsg i) hβ hb).1).const_mul _
  have hm₁ (i : Fin m) : (∫ v, d i v ∂directionLaw n) ≤ 0.8 * g ^ 2 / m := by
    have h := mean_row_factor hn (hiso i) (hsg i) hβ hb
    have he : β / (1 - β) = ρ * g := by
      unfold β
      have hpos : 0 < 1 + ρ * g := by unfold ρ; positivity
      field_simp
      ring
    have hρ₂ : ρ ^ 2 = (n : ℝ) / m := Real.sq_sqrt (by positivity)
    rw [he, mul_pow, hρ₂] at h
    unfold d φ
    rw [integral_const_mul, integral_sub (integrable_const _) (row_factor_average (hsg i) hβ hb).1,
      integral_const, probReal_univ, one_smul]
    have heq : 16/15 * (3 / (4 * n) * ((n : ℝ) / m * g ^ 2)) = 0.8 * g ^ 2 / m := by
      field_simp
      ring
    linarith only [h, heq]
  let D (v : EuclideanSpace ℝ (Fin n)) := ∑ i, d i v
  have hD : Integrable D (directionLaw n) := integrable_finsetSum _ fun i _ => hd i
  let t := 0.8 * g ^ 2
  have hmean : (∫ v, D v ∂directionLaw n) ≤ t := by
    unfold D
    rw [integral_finsetSum _ fun i _ => hd i]
    exact (sum_le_sum (fun i _ => hm₁ i)).trans_eq (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)])
  obtain ⟨hint, hprod⟩ := row_factor_product hi hsg hβ hb
  change Real.exp (-0.8 * g^2) ≤ ∫ ω, (1-β)^((m:ℝ)/2) * spherical (directionLaw n) β (A ω) ∂μ
  rw [hprod, neg_mul]
  have hlin : Integrable (fun v => 1 + t - D v) (directionLaw n) :=
    (integrable_const _).sub hD
  refine le_trans ?_ (integral_mono_ae (hlin.const_mul (Real.exp (-t))) hint ?_)
  · rw [integral_const_mul, integral_sub (integrable_const _) hD, integral_const,
      probReal_univ, one_smul]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith only [hmean])
  · filter_upwards [directionLaw_unit] with v hv
    calc
      _ ≤ Real.exp (-t) * Real.exp (t - D v) :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (t - D v)]) (Real.exp_pos _).le
      _ = ∏ i, Real.exp (-(d i v)) := by
        rw [← Real.exp_add, ← Real.exp_sum, sum_neg_distrib]
        unfold D
        ring_nf
      _ ≤ _ := by
        refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
        have h := row_factor_bounds (hiso i) (hsg i) hβ hβ' hv
        simpa only [d, φ, neg_mul] using row_factor_exp_bound h.1 h.2

end SphericalMean

section RowComparison

open MeasureTheory ProbabilityTheory NLAlib Real

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Gaussian linearisation of the row exponential, written
as a Lebesgue integral to allow comparison of two Gaussian densities. -/
private lemma gaussian_linearisation {X : Ω → ℝ} (hx : HasSubgaussianMGF X 1 μ)
    {b : NNReal} (hb : 0 < b) (hb' : (b : ℝ) < 1) :
    Integrable (fun z => gaussianPDFReal 0 b z * mgf X μ z) ∧
    (∫ z, gaussianPDFReal 0 b z * mgf X μ z) = ∫ ω, Real.exp (b * X ω ^ 2 / 2) ∂μ := by
  let f (ω : Ω) (z : ℝ) := gaussianPDFReal 0 b z * Real.exp (z * X ω)
  have hpos (ω) (z) : 0 ≤ f ω z := mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le
  have he (ω : Ω) : (∫ z, f ω z) = Real.exp (b * X ω ^ 2 / 2) := by
    have h := mgf_gaussianReal (μ := 0) (v := b) (X := id) Measure.map_id (X ω)
    rw [mgf, integral_gaussianReal_eq_integral_smul hb.ne', zero_mul, zero_add] at h
    simpa only [f, smul_eq_mul, id_eq, mul_comm (X ω)] using h
  have hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod volume) := by
    exact ((measurable_gaussianPDFReal 0 b).comp measurable_snd).aemeasurable.mul
      (Real.measurable_exp.comp_aemeasurable
        (measurable_snd.aemeasurable.mul hx.aemeasurable.comp_fst)) |>.aestronglyMeasurable
  have hi : Integrable (Function.uncurry f) (μ.prod volume) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · exact ae_of_all _ fun ω => Integrable.of_integral_ne_zero
        (show (∫ z, f ω z) ≠ 0 by rw [he]; exact (Real.exp_pos _).ne')
    · simp only [Function.uncurry_apply_pair, norm_of_nonneg (hpos _ _), he]
      have ht : 2 * ((b : ℝ) / 2) * ((1 : NNReal) : ℝ) < 1 := by
        rw [NNReal.coe_one]; linarith
      simpa only [div_mul_eq_mul_div] using hx.integrable_exp_mul_sq ht
  have hmgf (z : ℝ) : (∫ ω, f ω z ∂μ) = gaussianPDFReal 0 b z * mgf X μ z :=
    integral_const_mul _ _
  simp_rw [← hmgf]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi]
  simp_rw [he]

lemma pdf_identity {t b : NNReal} (ht : 0 < (t : ℝ))
    (hb : (b : ℝ) = t / (1 + (t : ℝ))) (z : ℝ) :
    √(1 - (b : ℝ)) * gaussianPDFReal 0 b z =
      gaussianPDFReal 0 t z * Real.exp (-(z ^ 2) / 2) := by
  have hbp : 0 < (b : ℝ) := hb.symm ▸ (by positivity)
  have h1 : 0 < 1 - (b : ℝ) := sub_pos.mpr (by rw [hb, div_lt_iff₀ (by positivity)]; linarith)
  have he : -(z ^ 2) / (2 * (b : ℝ)) =
      -(z ^ 2) / (2 * (t : ℝ)) + -(z ^ 2) / 2 := by rw [hb]; field_simp; ring
  have hs : √(2 * π * b) = √(2 * π * t) * √(1 - (b : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), hb]
    congr 1
    field_simp
    ring
  simp only [gaussianPDFReal, sub_zero, hs, he, Real.exp_add]
  have hpos := Real.sqrt_pos.mpr h1
  field_simp

/-- The MGF deficit is integrated against the Gaussian of variance t. -/
lemma deficit_integral {X : Ω → ℝ} (hx : HasSubgaussianMGF X 1 μ)
    {t : NNReal} (ht : 0 < (t : ℝ)) :
    let b := (t : ℝ) / (1 + t)
    let D := fun z : ℝ => 1 - Real.exp (-(z ^ 2) / 2) * mgf X μ z
    Integrable (fun z => gaussianPDFReal 0 t z * D z) ∧
    (∫ z, gaussianPDFReal 0 t z * D z) =
      1 - √(1-b) * ∫ ω, Real.exp (b * X ω ^ 2 / 2) ∂μ := by
  intro b D
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1 := by unfold b; rw [div_lt_iff₀ (by positivity)]; linarith
  let B : NNReal := ⟨b, hb.le⟩
  obtain ⟨hi, he⟩ := gaussian_linearisation hx (b := B) (NNReal.coe_pos.mp hb) hb'
  have hid (z : ℝ) : gaussianPDFReal 0 t z * D z =
      gaussianPDFReal 0 t z - √(1-b) * (gaussianPDFReal 0 B z * mgf X μ z) := by
    have hpdf : √(1 - b) * gaussianPDFReal 0 B z =
        gaussianPDFReal 0 t z * Real.exp (-(z ^ 2) / 2) := pdf_identity (b := B) ht rfl z
    rw [← mul_assoc (√(1-b)), hpdf]
    unfold D
    ring
  simp_rw [hid]
  refine ⟨(integrable_gaussianPDFReal _ _).sub (hi.const_mul _), ?_⟩
  rw [integral_sub (integrable_gaussianPDFReal _ _) (hi.const_mul _),
    integral_gaussianPDFReal_eq_one _ (NNReal.coe_ne_zero.mp ht.ne'), integral_const_mul, he]
  rfl

private lemma pdf_compare {t T : NNReal} (ht : 0 < (t : ℝ)) (hle : (t : ℝ) ≤ T) (z : ℝ) :
    √((t : ℝ) / T) * gaussianPDFReal 0 t z ≤ gaussianPDFReal 0 T z := by
  have hT := ht.trans_le hle
  unfold gaussianPDFReal
  rw [← mul_assoc, Real.sqrt_div ht.le, Real.sqrt_mul (show 0 ≤ 2 * π by positivity),
    Real.sqrt_mul (show 0 ≤ 2 * π by positivity)]
  have hp : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [show √(t : ℝ) / √(T : ℝ) * (√(2 * π) * √(t : ℝ))⁻¹ =
    (√(2 * π) * √(T : ℝ))⁻¹ by field_simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  gcongr

theorem row_factor_compare {a : Ω → Fin n → ℝ} (hsg : IsSubgaussianVector a 1 μ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {t T : ℝ} (ht : 0 < t) (hle : t ≤ T) :
    √(t / T) * (1 - rowFactor μ a (t / (1+t)) v) ≤ 1 - rowFactor μ a (T / (1+T)) v := by
  let X (ω : Ω) := v.ofLp ⬝ᵥ a ω
  have hx : HasSubgaussianMGF X 1 μ := by
    have hnorm : ‖WithLp.toLp 2 v.ofLp‖₊ = 1 := by
      rw [← NNReal.coe_eq_one, coe_nnnorm, WithLp.toLp_ofLp, hv]
    simpa only [RCLike.re_to_real, hnorm, one_pow, mul_one] using hsg.hasSubgaussianMGF v.ofLp
  have hT := ht.trans_le hle
  obtain ⟨hi, he⟩ := deficit_integral hx (t := ⟨t, ht.le⟩) ht
  obtain ⟨hi', he'⟩ := deficit_integral hx (t := ⟨T, hT.le⟩) hT
  refine le_trans (le_of_eq (congrArg (√(t / T) * ·) he.symm)) (le_trans ?_ he'.le)
  rw [← integral_const_mul]
  apply integral_mono (hi.const_mul _) hi'
  intro z
  dsimp only
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (pdf_compare (t := ⟨t, ht.le⟩)
    (T := ⟨T, hT.le⟩) ht hle z) ?_
  have h := hx.mgf_le z
  rw [NNReal.coe_one, one_mul] at h
  refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]

end RowComparison

section SphericalRatio

open MeasureTheory ProbabilityTheory NLAlib Real Finset

private lemma power_comparison {c y z : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hz : 0.9 ≤ z) (hz' : z ≤ 1) (h : c * (1-z) ≤ 1-y) :
    y ≤ z ^ (max 0 (1 - 9/8*(1-c))) := by
  rcases le_total (1 - 9/8 * (1-c)) 0 with h₀ | h₀
  · rw [max_eq_left h₀, Real.rpow_zero]
    linarith only [h, mul_nonneg hc (sub_nonneg.mpr hz')]
  rw [max_eq_right h₀]
  have hp : 0 < z := by linarith only [hz]
  have hlin : 1 - z ≤ z * (9/8 * (-Real.log z)) := by
    have hl : 1 - z ≤ -Real.log z := by linarith only [Real.log_le_sub_one_of_pos hp]
    rw [← mul_assoc]
    exact hl.trans (le_mul_of_one_le_left ((sub_nonneg.mpr hz').trans hl) (by linarith only [hz]))
  rw [Real.rpow_def_of_pos hp, show Real.log z * (1 - 9/8 * (1-c)) =
    Real.log z + (1-c) * (9/8 * (-Real.log z)) by ring, Real.exp_add, Real.exp_log hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le)
  linarith only [h, mul_le_mul_of_nonneg_left hlin (sub_nonneg.mpr hc')]

variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrated comparison of the two spherical averages. We use a weighted
arithmetic-geometric mean inequality at the known lower bound for E[L_g]. -/
theorem spherical_ratio {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    {g r : ℝ} (hg : 0 < g) (hg' : g < 1) (hr : 0 < r) (hr' : r < 1) :
    (∫ ω, abelL (1/r) (A ω) ∂μ) ≤
      Real.exp (0.9 * g^2 * (1-√(r*g))) * (∫ ω, abelL g (A ω) ∂μ) := by
  let ρ := √((n : ℝ) / m)
  let β := fun t : ℝ => ρ * t / (1 + ρ * t)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm := hn.trans hnm
  have hp : 0 < ρ := by unfold ρ; positivity
  have hρ : ρ ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hnm))
  have hb (t : ℝ) (ht : 0 < t) : 0 ≤ β t ∧ β t < 1 := by
    unfold β
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hb' : β g ≤ 1/2 := by
    unfold β
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_of_le_one_left hg.le hρ, hg']
  let φ (t : ℝ) (i : Fin m) := rowFactor μ (fun ω => A ω i) (β t)
  let F (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) := ∏ i, φ t i v
  have hF (t : ℝ) (ht : 0 < t) : Integrable (F t) (directionLaw n) ∧
      (∫ ω, abelL t (A ω) ∂μ) = ∫ v, F t v ∂directionLaw n :=
    row_factor_product hi hsg (hb t ht).1 (hb t ht).2
  obtain ⟨hi₁, he₁⟩ := hF g hg
  obtain ⟨hi₂, he₂⟩ := hF (1/r) (by positivity)
  rw [he₁, he₂]
  let c := √(r*g)
  let α := max 0 (1 - 9/8 * (1-c))
  let T := Real.exp (-0.8 * g ^ 2)
  have hT : T ≤ ∫ v, F g v ∂directionLaw n :=
    (spherical_mean hn hnm hi hiso hsg hg hg').trans_eq he₁
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc' : c ≤ 1 := Real.sqrt_le_one.mpr (mul_le_one₀ hr'.le hg.le hg'.le)
  have ha : 0 ≤ α := le_max_left _ _
  have ha' : α ≤ 1 := max_le zero_le_one (by linarith only [hc'])
  have hTp : 0 < T := Real.exp_pos _
  have ht : ρ * g ≤ ρ * (1/r) := by
    gcongr
    rw [le_div_iff₀ hr]
    exact mul_le_one₀ hg'.le hr.le hr'.le
  have hpoint (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
      F (1/r) v * T ^ (1-α) ≤ α * F g v + (1-α)*T := by
    have hφ (i : Fin m) : 0.9 ≤ φ g i v ∧ φ g i v ≤ 1 :=
      row_factor_bounds (hiso i) (hsg i) (hb g hg).1 hb' hv
    have hφ₀ (i : Fin m) : 0 ≤ φ g i v := le_trans (by norm_num) (hφ i).1
    have hφ₂ (i : Fin m) : 0 ≤ φ (1/r) i v :=
      mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg (fun _ => (Real.exp_pos _).le))
    have hprod : F (1/r) v ≤ F g v ^ α := by
      unfold F
      rw [← Real.finsetProd_rpow _ _ (fun i _ => hφ₀ i)]
      refine prod_le_prod (fun i _ => hφ₂ i) fun i _ =>
        power_comparison hc hc' (hφ i).1 (hφ i).2 ?_
      have h := row_factor_compare (hsg i) hv (by positivity) ht
      rw [show ρ * g / (ρ * (1/r)) = r * g by field_simp] at h
      exact h
    exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans
      (Real.geom_mean_le_arith_mean2_weighted ha (sub_nonneg.mpr ha')
        (prod_nonneg fun i _ => hφ₀ i) hTp.le (by ring))
  have hi₃ := integral_mono_ae (hi₂.mul_const (T ^ (1-α)))
    ((hi₁.const_mul α).fun_add (integrable_const ((1-α)*T)))
    (directionLaw_unit.mono hpoint)
  rw [integral_mul_const, integral_add (hi₁.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hi₃
  have hle : (∫ v, F (1/r) v ∂directionLaw n) * T ^ (1-α) ≤ ∫ v, F g v ∂directionLaw n := by
    linarith only [hi₃, mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr ha')]
  have hinv : (T ^ (1-α))⁻¹ ≤ Real.exp (0.9 * g^2 * (1-c)) := by
    unfold T
    rw [← Real.exp_mul, ← Real.exp_neg, Real.exp_le_exp]
    have h : 1 - 9/8 * (1-c) ≤ α := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg g)]
  have hTp' : 0 < T ^ (1-α) := Real.rpow_pos_of_pos hTp _
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hinv (hTp.le.trans hT))
  rw [← div_eq_mul_inv, le_div_iff₀ hTp']
  exact hle

end SphericalRatio

section SphericalSecond

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Average an integrable bound over directions. Pass to the law of the
matrix so that the integrand is jointly measurable on the product space. -/
private lemma compare_average {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A : Ω → X} (hA : AEMeasurable A μ) {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : X → Y → ℝ} (hf : Measurable (Function.uncurry f)) (h₀ : ∀ B v, 0 ≤ f B v)
    {K : Y → ℝ} (hK : Integrable K ν)
    (hdir : ∀ᵐ v ∂ν, Integrable (fun ω => f (A ω) v) μ ∧ (∫ ω, f (A ω) v ∂μ) ≤ K v) :
    Integrable (fun ω => ∫ v, f (A ω) v ∂ν) μ ∧
      (∫ ω, ∫ v, f (A ω) v ∂ν ∂μ) ≤ ∫ v, K v ∂ν := by
  have := Measure.isProbabilityMeasure_map hA
  have hmap : ∀ᵐ v ∂ν, Integrable (fun B => f B v) (μ.map A) ∧
      (∫ B, f B v ∂μ.map A) ≤ K v := by
    filter_upwards [hdir] with v hv
    have hm : Measurable (fun B => f B v) := hf.comp (measurable_id.prodMk measurable_const)
    rw [integrable_map_measure hm.aestronglyMeasurable hA, integral_map hA hm.aestronglyMeasurable]
    exact hv
  have hi : Integrable (Function.uncurry f) ((μ.map A).prod ν) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr
      ⟨hmap.mono fun _ h => h.1, hK.mono' hf.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
    filter_upwards [hmap] with v hv
    rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair, norm_of_nonneg (h₀ _ _)]
    exact hv.2
  refine ⟨hi.integral_prod_left.comp_aemeasurable hA, ?_⟩
  rw [← integral_map hA hf.stronglyMeasurable.integral_prod_right.aestronglyMeasurable,
    integral_integral_swap hi]
  exact integral_mono_ae hi.integral_prod_right hK (hmap.mono fun _ h => h.2)

local notation "E" => EuclideanSpace ℝ
variable {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {g : ℝ}

/-- The second spherical moment for all 0 < g < 1. -/
theorem spherical_second (hn : 1 ≤ n) (hnm : n ≤ m)
    (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hg : 0 < g) (hg' : g < 1) :
    let ρ := √((n:ℝ)/m)
    let β := ρ*g/(1+ρ*g)
    let L := fun ω => (1-β)^((m:ℝ)/2) * spherical (directionLaw n) β (A ω)
    Integrable (fun ω => (L ω)^2) μ ∧ (∫ ω, (L ω)^2 ∂μ) ≤ (1-g^2)^(-(1:ℝ)/2) := by
  intro ρ β L
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hA : AEMeasurable A μ := aemeasurable_pi_lambda _ fun i => (hsg i).aemeasurable
  let ν := directionLaw n
  let c := (1-β)^((m:ℝ)/2)
  let F := fun (B : Matrix (Fin m) (Fin n) ℝ) v => c * sphericalWeight β B v
  let H := fun B (p : E (Fin n) × E (Fin n)) => F B p.1 * F B p.2
  let K := fun p : E (Fin n) × E (Fin n) => (1-(ρ*g)^2 * ⟪p.1,p.2⟫^2)^(-(m:ℝ)/2)
  have hunit : ∀ᵐ p ∂ν.prod ν, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 :=
    (Measure.quasiMeasurePreserving_fst.ae directionLaw_unit).and
      (Measure.quasiMeasurePreserving_snd.ae directionLaw_unit)
  have hK : Integrable K (ν.prod ν) := by
    have hpos : 0 < 1 - g^2 := sub_pos.mpr (pow_lt_one₀ hg.le hg' (by decide))
    have hmeas : Measurable K := by
      unfold K
      exact (Continuous.measurable (by fun_prop :
        Continuous fun p : E (Fin n) × E (Fin n) => 1-(ρ*g)^2 * ⟪p.1,p.2⟫^2)).pow measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((1-g^2)^(-(m:ℝ)/2)) ?_
    filter_upwards [hunit] with p hp
    have hle := sub_le_sub_left (correlation_range hn hnm g hp.1 hp.2) 1
    unfold K ρ
    rw [norm_of_nonneg (rpow_nonneg (hpos.le.trans hle) _)]
    exact rpow_le_rpow_of_nonpos hpos hle (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hH : Measurable (Function.uncurry H) := by
    apply Continuous.measurable
    simp only [H, F, sphericalWeight, EuclideanSpace.norm_toLp_sq_eq_sum_sq,
      Matrix.mulVec, dotProduct]
    fun_prop
  have h₀ : ∀ B p, 0 ≤ H B p := by
    intro B p
    unfold H F
    rw [mul_mul_mul_comm, ← sq]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (exp_pos _).le (exp_pos _).le)
  have hdir : ∀ᵐ p ∂ν.prod ν, Integrable (fun ω => H (A ω) p) μ ∧
      (∫ ω, H (A ω) p ∂μ) ≤ K p := by
    filter_upwards [hunit] with p hp
    exact pair_mgf hn hnm hi hsg hg hg' p.1 p.2 hp.1 hp.2
  have he (ω : Ω) : L ω ^ 2 = ∫ p, H (A ω) p ∂ν.prod ν := by
    unfold H
    rw [integral_prod_mul, ← sq]
    unfold F
    rw [integral_const_mul]
    rfl
  simp_rw [he]
  obtain ⟨hint, hle⟩ := compare_average hA hH h₀ hK hdir
  refine ⟨hint, hle.trans ?_⟩
  rw [integral_prod K hK]
  have hpoint : ∀ᵐ v ∂ν, (∫ w, K (v,w) ∂ν) ≤ (1-g^2)^(-(1:ℝ)/2) := by
    filter_upwards [directionLaw_unit] with v hv
    exact direction_second hn hnm hg hg' v hv
  exact (integral_mono_ae hK.integral_prod_left (integrable_const _) hpoint).trans_eq (by simp)

end SphericalSecond

end SubGaussian.UpperTails
