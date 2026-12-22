import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ConditionalProbability
import NLAlib.ForMathlib.Topology.MetricSpace.CoveringNumbers
import NLAlib.Probability.SubGaussianVector.Norm
import SingularValueBounds.UnitUpper.Stopping

/-! # Fixed directions, spherical integrals and polar integration -/

namespace SubGaussian.UpperTails

section LargeDeviation

open scoped Matrix

/-- A net of unit vectors approximates the largest singular value with a
quadratic loss in the radius. Take the point nearest a right singular vector. -/
theorem net_witness {m n : ℕ} [Nonempty (Fin m)] (A : Matrix (Fin m) (Fin n) ℝ)
    {η : NNReal} {N : Finset (EuclideanSpace ℝ (Fin n))}
    (hunit : (N : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.sphere 0 1)
    (hcov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (N : Set _))
    (hA : 0 < NLAlib.specNorm A) :
    ∃ x ∈ N, (1 - (η : ℝ) ^ 2 / 2) * NLAlib.specNorm A ≤ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ := by
  obtain ⟨u, hu, huA⟩ := NLAlib.exists_norm_eq_one_and_norm_mulVec_eq_specNorm Aᵀ
  rw [NLAlib.specNorm_transpose] at huA
  let y := (NLAlib.specNorm A)⁻¹ • (Aᵀ *ᵥ u)
  have hy : ‖WithLp.toLp 2 y‖ = 1 := by
    unfold y
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity), huA,
      inv_mul_cancel₀ hA.ne']
  obtain ⟨x, hx, hnear⟩ := hcov.exists_mem_norm_toLp_sub_le hy
  refine ⟨x, hx, ?_⟩
  have hx₁ : ‖WithLp.toLp 2 x.ofLp‖ = 1 := mem_sphere_zero_iff_norm.mp (hunit hx)
  have hdist := pow_le_pow_left₀ (norm_nonneg _) hnear 2
  rw [WithLp.toLp_sub, norm_sub_sq_real, hy, hx₁,
    EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at hdist
  have hdot : 1 - (η : ℝ) ^ 2 / 2 ≤ y ⬝ᵥ x.ofLp := by linarith only [hdist]
  unfold y at hdot
  rw [smul_dotProduct, smul_eq_mul, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    ← div_eq_inv_mul, le_div_iff₀ hA] at hdot
  have hcs := real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 (A *ᵥ x.ofLp))
  rw [hu, one_mul, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at hcs
  exact hdot.trans hcs

/-- The covering cost for the radius used.
Here `a = √m` and `b = √n`. Use the tangent to the logarithm at 5. -/
private lemma covering_cost {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 < s) :
    b ^ 2 * Real.log (1 + 2 / √(b / (a + b + s))) ≤
      13 / 8 * b ^ 2 + (a + s - 3 * b) * b / 10 := by
  let y := 1 / √(b / (a + b + s))
  have hy : y ^ 2 * b = a + b + s := by
    unfold y
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hpos : 0 < 1 + 2 * y := by unfold y; positivity
  have hlog : Real.log (1 + 2 * y) ≤ 13 / 8 + ((1 + 2 * y) / 5 - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hpos (show (0 : ℝ) < 5 by norm_num))
    rw [Real.log_div hpos.ne' (by norm_num)] at h
    linarith only [h, Real.log_five_lt_d9]
  have hh : Real.log (1 + 2 * y) * b ≤ 13 / 8 * b + (a + s - 3 * b) / 10 := by
    linarith only [mul_le_mul_of_nonneg_right hlog hb.le, hy,
      mul_nonneg (sq_nonneg (y - 2)) hb.le]
  rw [show 2 / √(b / (a + b + s)) = 2 * y by unfold y; ring]
  linarith only [mul_le_mul_of_nonneg_right hh hb.le]

/-- For large deviations, the sub-Gaussian squared norm bound for a fixed
direction pays for a union bound over the net. -/
lemma large_scalar {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {s : ℝ}
    (hs : 2 * √n ≤ s) (hmul : √m * √n ≤ s ^ 2) :
    let η := √(√n / (√m + √n + s))
    let t := s ^ 2 / 2 + n * Real.log (1 + 2 / η)
    0 ≤ t ∧ (m : ℝ) + 2 * √(m * t) + 2 * t ≤ (√m + s + √n / 2) ^ 2 ∧
      (1 + 2 / η) ^ n * Real.exp (-t) ≤ Real.exp (-(s ^ 2) / 2) := by
  intro η t
  have hb : 0 < √n := by positivity
  have hba : √n ≤ √m := Real.sqrt_le_sqrt (by exact_mod_cast hnm)
  have hs₀ : 0 < s := by linarith
  have hη : 0 < η := by unfold η; positivity
  have hlog : 0 ≤ Real.log (1 + 2 / η) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  refine ⟨by unfold t; positivity, ?_, ?_⟩
  · have hcost := covering_cost (Real.sqrt_nonneg m) hb hs₀
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hcost
    have hsb := mul_le_mul_of_nonneg_right hs hb.le
    have hroot : √t ≤ s := by
      rw [Real.sqrt_le_left hs₀.le]
      unfold t η
      linarith only [hcost, hmul, hsb,
        sq_nonneg (s - 2 * √n), Real.sq_sqrt (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) n]
    rw [Real.sqrt_mul (Nat.cast_nonneg m)]
    have hprod := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg m)
    unfold t η at hprod ⊢
    linarith only [hprod, hcost, hsb, mul_le_mul_of_nonneg_right hba hb.le,
      Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (Nat.cast_nonneg n)]
  · have hpow : (1 + 2 / η) ^ n = Real.exp (n * Real.log (1 + 2 / η)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold t
    linarith

end LargeDeviation

section Net

open MeasureTheory ProbabilityTheory NLAlib
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}

omit [IsProbabilityMeasure μ] in
/-- In a fixed unit direction the entries of `A v` are independent and have proxy one. -/
lemma isSubgaussian_mulVec (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    IsSubgaussianVector (fun ω => A ω *ᵥ v.ofLp) 1 μ := by
  apply IsSubgaussianVector.of_iIndepFun
  · exact hi.comp (fun _ a => a ⬝ᵥ v.ofLp) (fun _ => by unfold dotProduct; fun_prop)
  · intro i
    have hnorm : ‖WithLp.toLp 2 v.ofLp‖₊ = 1 := by
      rw [← NNReal.coe_eq_one, coe_nnnorm, WithLp.toLp_ofLp, hv]
    simpa only [hnorm, one_pow, mul_one, RCLike.re_to_real, dotProduct_comm v.ofLp,
      Matrix.mulVec] using (hsg i).hasSubgaussianMGF v.ofLp

omit [IsProbabilityMeasure μ] in
private lemma fixed_direction (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (m : ℝ) + 2 * √(m * t) + 2 * t ≤ ‖WithLp.toLp 2 (A ω *ᵥ v.ofLp)‖ ^ 2}
      ≤ Real.exp (-t) := by
  simpa only [NNReal.coe_one, one_mul, Fintype.card_fin] using
    (isSubgaussian_mulVec hi hsg v hv).measureReal_norm_sq_ge_le one_ne_zero ht

/-- The large-deviation part of the bound, by a finite net of the unit sphere. -/
theorem large (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    {s : ℝ} (hs : 2 * √n ≤ s) (hmul : √m * √n ≤ s ^ 2) :
    (μ {ω | singularValues (A ω) 0 ≥ √m + √n + s}).toReal ≤ Real.exp (-(s^2)/2) := by
  have hm := hn.trans hnm
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hs₀ : 0 ≤ s := le_trans (by positivity) hs
  let r := √m + √n + s
  have hr : 0 < r := by unfold r; positivity
  let η := √(√n / r)
  have hη : 0 < η := by unfold η; positivity
  let t := s ^ 2 / 2 + n * Real.log (1 + 2 / η)
  obtain ⟨ht, hsq, hcost⟩ := large_scalar hn hnm hs hmul
  obtain ⟨N, hunit, hcov, hcard⟩ := Metric.exists_finset_isCover_sphere_card_le
    (EuclideanSpace ℝ (Fin n)) (ε := ⟨η, hη.le⟩) hη
  have hN : (N.card : ℝ) ≤ (1 + 2 / η) ^ n := by
    simp at hcard
    exact hcard
  let E := fun v : EuclideanSpace ℝ (Fin n) =>
    {ω | (m : ℝ) + 2 * √(m * t) + 2 * t ≤ ‖WithLp.toLp 2 (A ω *ᵥ v.ofLp)‖ ^ 2}
  have hsub : {ω | singularValues (A ω) 0 ≥ r} ⊆ ⋃ v ∈ N, E v := by
    intro ω hω
    change r ≤ singularValues (A ω) 0 at hω
    rw [singularValues_zero_eq_specNorm] at hω
    obtain ⟨v, hv, hAv⟩ := net_witness (A ω) hunit hcov (hr.trans_le hω)
    refine Set.mem_iUnion₂.mpr ⟨v, hv, hsq.trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
    have heq : (1 - η ^ 2 / 2) * r = √m + s + √n / 2 := by
      unfold η
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      unfold r
      ring
    have hpos : 0 ≤ 1 - η ^ 2 / 2 :=
      nonneg_of_mul_nonneg_left (heq.symm ▸ (by positivity : 0 ≤ √m + s + √n / 2)) hr
    exact heq.symm.le.trans ((mul_le_mul_of_nonneg_left hω hpos).trans hAv)
  calc
    _ ≤ μ.real (⋃ v ∈ N, E v) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ v ∈ N, μ.real (E v) := measureReal_biUnion_finset_le N E
    _ ≤ ∑ _v ∈ N, Real.exp (-t) := Finset.sum_le_sum fun v hv =>
      fixed_direction hi hsg v (mem_sphere_zero_iff_norm.mp (hunit hv)) ht
    _ = N.card * Real.exp (-t) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + 2 / η) ^ n * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
    _ ≤ _ := hcost

end Net

section Spherical

open MeasureTheory ProbabilityTheory NLAlib
open scoped Matrix

variable {m n : ℕ}

noncomputable def sphericalWeight (β : ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (β * ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ^ 2 / 2)

/-- The spherical integral at parameter β and direction law ν. -/
noncomputable def spherical (ν : Measure (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∫ v, sphericalWeight β B v ∂ν

private lemma measurable_weight (m n : ℕ) (β : ℝ) :
    Measurable (Function.uncurry (sphericalWeight (m := m) (n := n) β)) := by
  apply Continuous.measurable
  change Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
    sphericalWeight β p.1 p.2)
  simp only [sphericalWeight, EuclideanSpace.norm_toLp_sq_eq_sum_sq,
    Matrix.mulVec, dotProduct]
  fun_prop

theorem measurable_spherical (m : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin n))) [SFinite ν]
    (β : ℝ) : Measurable (spherical (m := m) ν β) :=
  (measurable_weight m n β).stronglyMeasurable.integral_prod_right.measurable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → Matrix (Fin m) (Fin n) ℝ}

omit [IsProbabilityMeasure μ] in
/-- In each unit direction the transform of the squared norm is bounded by
the corresponding chi-squared transform. -/
private lemma integral_weight (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    Integrable (fun ω => sphericalWeight β (A ω) v) μ ∧
    (∫ ω, sphericalWeight β (A ω) v ∂μ) ≤ (1 - β) ^ (-(m : ℝ) / 2) := by
  have hAv := isSubgaussian_mulVec hi hsg v hv
  have he : 2 * (β / 2) * ((1 : NNReal) : ℝ) = β := by rw [NNReal.coe_one]; ring
  have ht := he.trans_lt hβ'
  simpa only [sphericalWeight, div_mul_eq_mul_div, he, Fintype.card_fin, neg_div] using
    And.intro (hAv.integrable_exp_mul_norm_sq ht)
      (hAv.integral_exp_mul_norm_sq_le (by positivity) ht)

/-- The direction law need only be supported on the unit sphere. Pass to the
law of A before applying Fubini, since its rows are a.e. measurable. -/
theorem integral_spherical_swap (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    Integrable (fun ω => spherical ν β (A ω)) μ ∧
    Integrable (fun v => ∫ ω, sphericalWeight β (A ω) v ∂μ) ν ∧
    (∫ ω, spherical ν β (A ω) ∂μ) = ∫ v, ∫ ω, sphericalWeight β (A ω) v ∂μ ∂ν := by
  have hA : AEMeasurable A μ :=
    aemeasurable_pi_lambda (fun ω i => A ω i) (fun i => (hsg i).aemeasurable)
  have := Measure.isProbabilityMeasure_map hA
  let f := sphericalWeight (m := m) (n := n) β
  let c := (1 - β) ^ (-(m : ℝ) / 2)
  have hf : Measurable (Function.uncurry f) := measurable_weight m n β
  have hm (v : EuclideanSpace ℝ (Fin n)) : Measurable (fun B => f B v) := by
    have he : Measurable (fun B : Matrix (Fin m) (Fin n) ℝ => (B, v)) :=
      measurable_id.prodMk measurable_const
    have hcomp := hf.comp he
    exact hcomp
  have heq (v : EuclideanSpace ℝ (Fin n)) :
      (∫ B, f B v ∂μ.map A) = ∫ ω, sphericalWeight β (A ω) v ∂μ :=
    integral_map hA (hm v).aestronglyMeasurable
  have hdir : ∀ᵐ v ∂ν, Integrable (fun B => f B v) (μ.map A) ∧
      (∫ B, f B v ∂μ.map A) ≤ c := by
    filter_upwards [hν] with v hv
    rw [integrable_map_measure (hm v).aestronglyMeasurable hA, heq]
    exact integral_weight hi hsg v hv hβ hβ'
  have hint : Integrable (Function.uncurry f) ((μ.map A).prod ν) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr
      ⟨hdir.mono fun _ h => h.1, ?_⟩
    refine (integrable_const c).mono'
      hf.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hdir] with v hv
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hpos (B : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ f B v := (Real.exp_pos _).le
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hpos _)]
    exact hv.2
  simp_rw [← heq]
  refine ⟨hint.integral_prod_left.comp_aemeasurable hA, hint.integral_prod_right, ?_⟩
  rw [← integral_map hA (measurable_spherical m ν β).aestronglyMeasurable]
  unfold spherical
  exact integral_integral_swap hint

theorem integral_spherical_le (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    Integrable (fun ω => spherical ν β (A ω)) μ ∧
    (∫ ω, spherical ν β (A ω) ∂μ) ≤ (1 - β) ^ (-(m : ℝ) / 2) := by
  obtain ⟨ha, hv, heq⟩ := integral_spherical_swap hi hsg hν hβ hβ'
  refine ⟨ha, heq.trans_le ?_⟩
  exact (integral_mono_ae hv (integrable_const ((1 - β) ^ (-(m : ℝ) / 2)))
    (hν.mono fun v h => (integral_weight hi hsg v h hβ hβ').2)).trans_eq (by simp)

end Spherical

section Direction

open MeasureTheory ProbabilityTheory Metric NormedSpace Real

local notation "E" => EuclideanSpace ℝ

/-- The direction of a uniform point of the Euclidean unit ball. -/
noncomputable def directionLaw (n : ℕ) : Measure (E (Fin n)) :=
  (ProbabilityTheory.cond volume (closedBall (0 : E (Fin n)) 1)).map normalize

variable {n m : ℕ}

lemma measurable_normalize (n : ℕ) : Measurable (normalize : E (Fin n) → E (Fin n)) := by
  unfold NormedSpace.normalize
  fun_prop

instance directionLaw_prob (n : ℕ) : IsProbabilityMeasure (directionLaw n) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (closedBall (0 : E (Fin n)) 1)) :=
    cond_isProbabilityMeasure_of_finite (measure_closedBall_pos volume _ one_pos).ne'
      (measure_closedBall_lt_top.ne)
  exact Measure.isProbabilityMeasure_map (measurable_normalize n).aemeasurable

lemma directionLaw_unit [Nonempty (Fin n)] : ∀ᵐ v ∂directionLaw n, ‖v‖ = 1 := by
  rw [directionLaw, ae_map_iff (measurable_normalize n).aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)]
  simp only [norm_normalize_eq_one_iff]
  unfold ProbabilityTheory.cond
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

/-- A function of direction alone scales exactly with the volume of a ball. -/
lemma ball_direction (f : E (Fin n) → ℝ) (hf : Measurable f) {R : ℝ} (hr : 0 < R) :
    (∫ x in closedBall (0 : E (Fin n)) R, f (normalize x)) =
      R ^ n * volume.real (closedBall (0 : E (Fin n)) 1) * ∫ v, f v ∂directionLaw n := by
  let U := closedBall (0 : E (Fin n)) 1
  have hv : 0 < volume.real U :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne
  have he (x : E (Fin n)) :
      U.indicator (fun v => f (normalize v)) (R⁻¹ • x) =
      (closedBall 0 R).indicator (fun v => f (normalize v)) x := by
    have hm : R⁻¹ • x ∈ U ↔ x ∈ closedBall 0 R := by
      rw [show U = _ from rfl, mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul, div_le_one hr]
    by_cases h : x ∈ closedBall (0 : E (Fin n)) R
    · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h,
        normalize_smul_of_pos (inv_pos.mpr hr)]
    · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]
  have hi := Measure.integral_comp_inv_smul_of_nonneg volume
    (U.indicator (fun v => f (normalize v))) hr.le
  simp_rw [he] at hi
  rw [integral_indicator measurableSet_closedBall, integral_indicator measurableSet_closedBall,
    smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin] at hi
  rw [hi, directionLaw, integral_map (measurable_normalize n).aemeasurable hf.aestronglyMeasurable,
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change R ^ n * _ = R ^ n * volume.real U * ((volume.real U)⁻¹ * _)
  field_simp

/-- Exact shell formula for a bounded angular function. -/
lemma shell_direction (f : E (Fin n) → ℝ) (hf : Measurable f)
    {K : ℝ} (hb : ∀ v, ‖f (normalize v)‖ ≤ K) {R : ℝ} (hr : 1 ≤ R) :
    (∫ x in closedBall (0 : E (Fin n)) R \ closedBall 0 1, f (normalize x)) =
      (R ^ n - 1) * volume.real (closedBall (0 : E (Fin n)) 1) * ∫ v, f v ∂directionLaw n := by
  have hi : IntegrableOn (fun x => f (normalize x)) (closedBall (0 : E (Fin n)) R) volume :=
    (integrableOn_const (C := K) measure_closedBall_lt_top.ne).mono'
      (hf.comp (measurable_normalize n)).aestronglyMeasurable (ae_of_all _ hb)
  rw [setIntegral_sdiff measurableSet_closedBall hi (closedBall_subset_closedBall hr),
    ball_direction f hf (zero_lt_one.trans_le hr), ball_direction f hf one_pos, one_pow]
  ring

end Direction

section Polar

open MeasureTheory ProbabilityTheory Metric Real Set MeasurableSpace
open NormedSpace (normalize norm_smul_normalize)
open scoped ENNReal

noncomputable section

local notation "E" => EuclideanSpace ℝ

/-- Squared radius with the volume normalisation of the Euclidean unit ball. -/
def radial (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun y =>
    ENNReal.ofReal ((n:ℝ)/2 * volume.real (closedBall (0 : E (Fin n)) 1) * y ^ ((n:ℝ)/2 - 1))

variable {n : ℕ}

lemma radial_Iic (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    radial n (Iic a) =
    ENNReal.ofReal (√a ^ n * volume.real (closedBall (0 : E (Fin n)) 1)) := by
  let d := (n:ℝ)/2
  have hd : 0 < d := by unfold d; positivity
  have he : -1 < d-1 := by linarith
  let V := volume.real (closedBall (0 : E (Fin n)) 1)
  have hv : 0 ≤ V := measureReal_nonneg
  have hi : IntegrableOn (fun y => d * V * y ^ (d-1)) (Ioc 0 a) volume :=
    (intervalIntegral.intervalIntegrable_rpow' he (a := 0) (b := a)).1.const_mul _
  rw [radial, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm, Ioi_inter_Iic, ← ofReal_integral_eq_lintegral_ofReal hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact mul_nonneg (by positivity) (rpow_nonneg hy.1.le _))]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl he),
    sub_add_cancel, zero_rpow hd.ne', sub_zero, sqrt_eq_rpow, ← rpow_mul_natCast ha]
  congr 1
  rw [show (1:ℝ)/2 * (n:ℝ) = d by unfold d; ring]
  unfold V
  field_simp

def polar (v : E (Fin n)) : ℝ × E (Fin n) := (‖v‖ ^ 2, normalize v)

lemma polar_measurable (n : ℕ) : Measurable (polar (n := n)) :=
  (measurable_norm.pow_const 2).prodMk (measurable_normalize n)

/-- Under Lebesgue measure the angular and radial factors separate.
It suffices to check cones cut off at an arbitrary positive radius. -/
lemma polar_map (hn : 1 ≤ n) :
    volume.map (polar (n := n)) = (radial n).prod (directionLaw n) := by
  have hspan : (radial n).FiniteSpanningSetsIn (range Iic) := by
    refine ⟨fun k => Iic (k+1 : ℝ), fun k => ⟨_, rfl⟩, ?_, ?_⟩
    · intro k
      rw [radial_Iic hn (by positivity)]
      exact ENNReal.ofReal_lt_top
    · exact iUnion_eq_univ_iff.mpr fun x => ⟨⌊x⌋₊, (Nat.lt_floor_add_one x).le⟩
  symm
  refine Measure.prod_eq_generateFrom
    ((borel_eq_generateFrom_Iic ℝ).symm.trans BorelSpace.measurable_eq.symm)
    generateFrom_measurableSet isPiSystem_Iic isPiSystem_measurableSet hspan
    (directionLaw n).toFiniteSpanningSetsIn ?_
  rintro _ ⟨a,rfl⟩ S hS
  change MeasurableSet S at hS
  rw [Measure.map_apply (polar_measurable n) (measurableSet_Iic.prod hS)]
  rcases le_or_gt a 0 with ha | ha
  · have hz : radial n (Iic a) = 0 := by
      rw [radial, withDensity_apply _ measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic, Ioc_eq_empty (not_lt_of_ge ha)]
      simp
    rw [hz, zero_mul]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    apply measure_mono_null _ (measure_singleton (μ := volume) (0 : E (Fin n)))
    intro v hv
    exact norm_eq_zero.mp (by nlinarith [show ‖v‖^2 ≤ a from hv.1])
  let T := closedBall (0 : E (Fin n)) (√a) ∩ normalize ⁻¹' S
  have hpre : polar ⁻¹' (Iic a ×ˢ S) = T := by
    ext v
    simp [T, polar, le_sqrt (norm_nonneg _) ha.le]
  have ht := ball_direction (S.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hS)
    (sqrt_pos.mpr ha)
  have he (v : E (Fin n)) : S.indicator (fun _ => (1:ℝ)) (normalize v) =
      (NormedSpace.normalize ⁻¹' S).indicator (fun _ => (1:ℝ)) v := rfl
  simp_rw [he] at ht
  rw [setIntegral_indicator ((measurable_normalize n) hS), integral_indicator hS,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at ht
  rw [hpre, radial_Iic hn ha.le, ← ENNReal.ofReal_toReal (show volume T ≠ ⊤ from
    measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne)]
  change ENNReal.ofReal (volume.real T) = _
  rw [ht, ENNReal.ofReal_mul (by positivity), measureReal_def (μ := directionLaw n), ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Polar integration using squared radius and a probability law on directions. -/
theorem integral_polar (hn : 1 ≤ n) {f : E (Fin n) → ℝ} (hf : Measurable f)
    (hi : Integrable f volume) :
    (∫ x, f x) =
      (n:ℝ)/2 * volume.real (closedBall (0 : E (Fin n)) 1) *
      ∫ y in Ioi (0:ℝ), y ^ ((n:ℝ)/2-1) * ∫ v, f (√y • v) ∂directionLaw n := by
  let g := fun p : ℝ × E (Fin n) => f (√p.1 • p.2)
  have hg : Measurable g := hf.comp (measurable_fst.sqrt.smul measurable_snd)
  have he (x : E (Fin n)) : g (polar x) = f x := by
    simp [g, polar, sqrt_sq (norm_nonneg x)]
  have hint : Integrable g ((radial n).prod (directionLaw n)) := by
    rw [← polar_map hn, integrable_map_measure hg.aestronglyMeasurable
      (polar_measurable n).aemeasurable]
    simpa only [Function.comp_def, he] using hi
  have hr : SigmaFinite (radial n) := by
    unfold radial
    infer_instance
  have hmap := integral_map (μ := volume) (polar_measurable n).aemeasurable hg.aestronglyMeasurable
  simp_rw [he] at hmap
  rw [← hmap, polar_map hn, integral_prod g hint]
  let k := (n:ℝ)/2 * volume.real (closedBall (0 : E (Fin n)) 1)
  let w := fun y : ℝ => k * y ^ ((n:ℝ)/2-1)
  have hw : Measurable (fun y => (w y).toNNReal) := by unfold w; fun_prop
  unfold radial ENNReal.ofReal
  rw [integral_withDensity_eq_integral_smul hw, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy₀ : 0 < y := hy
  have hw₀ : 0 ≤ w y := by unfold w k; positivity
  dsimp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ hw₀, smul_eq_mul]
  unfold w k g
  rw [mul_assoc]

/-- Joint integrability in squared radius and direction. -/
theorem integrable_polar (hn : 1 ≤ n) {f : E (Fin n) → ℝ} (hf : Measurable f)
    (hi : Integrable f volume) :
    Integrable (fun p : ℝ × E (Fin n) => f (√p.1 • p.2)) ((radial n).prod (directionLaw n)) := by
  have hg : Measurable (fun p : ℝ × E (Fin n) => f (√p.1 • p.2)) :=
    hf.comp (measurable_fst.sqrt.smul measurable_snd)
  rw [← polar_map hn, integrable_map_measure hg.aestronglyMeasurable
    (polar_measurable n).aemeasurable]
  simpa [Function.comp_def, polar, sqrt_sq (norm_nonneg _)] using hi

instance sigmaFinite_radial (n : ℕ) : SigmaFinite (radial n) := by
  unfold radial
  infer_instance

lemma integrable_radial (hn : 1 ≤ n) {g : ℝ → ℝ} (hg : Integrable g (radial n)) :
    IntegrableOn (fun y => y ^ ((n:ℝ)/2 - 1) * g y) (Ioi 0) volume := by
  let k := (n:ℝ)/2 * volume.real (closedBall (0 : E (Fin n)) 1)
  have hk : 0 < k :=
    mul_pos (by positivity) (ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne'
      measure_closedBall_lt_top.ne)
  let w := fun y => k * (y:ℝ) ^ ((n:ℝ)/2 - 1)
  have hw : Measurable (fun y => (w y).toNNReal) := by unfold w; fun_prop
  have h := (integrable_withDensity_iff_integrable_smul hw).mp hg
  refine (h.div_const k).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy₀ : 0 < y := hy
  rw [NNReal.smul_def, Real.coe_toNNReal _ (by unfold w; positivity), smul_eq_mul]
  unfold w
  field_simp

end

end Polar

section Ellipsoid

open MeasureTheory Metric Real NLAlib Set
open scoped Matrix MatrixOrder ENNReal

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ}

/-- Evaluating the volume of the ellipsoid in polar coordinates gives the
angular integral. A linear change of variables gives the determinant. -/
theorem angular_power (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    let q := fun v : E (Fin n) => quadForm M v.ofLp
    Integrable (fun v => (q v)^(-(n:ℝ)/2)) (directionLaw n) ∧
    (∫ v, (q v)^(-(n:ℝ)/2) ∂directionLaw n) = (√M.det)⁻¹ := by
  intro q
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  let L := Matrix.toEuclideanLin C
  have hdet : M.det = L.det ^ 2 := by
    have hL : L.det = C.det := LinearMap.det_toLpLin 2 C
    rw [hL, hC, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, sq]
  have hd : L.det ≠ 0 := by
    intro h
    exact hM.det_pos.ne' (by rw [hdet, h, zero_pow (by decide)])
  have hq (v : E (Fin n)) : q v = ‖L v‖ ^ 2 := by
    unfold q L
    rw [hC, quadForm_conjTranspose_mul_self]
    rfl
  let K := closedBall (0 : E (Fin n)) 1
  let V := volume.real K
  have hV : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne'
    measure_closedBall_lt_top.ne
  let T := {p : ℝ × E (Fin n) | p.1 * q p.2 ≤ 1}
  have hc : Continuous L := L.continuous_of_finiteDimensional
  have hT : MeasurableSet T := by
    simp only [T, hq]
    exact measurableSet_le (measurable_fst.mul ((hc.measurable.comp measurable_snd).norm.pow_const 2))
      measurable_const
  have he : polar ⁻¹' T = L ⁻¹' K := by
    ext v
    simp only [mem_preimage, T, mem_ofPred_eq, polar, K, mem_closedBall_zero_iff, hq]
    rw [← mul_pow, ← Real.norm_of_nonneg (norm_nonneg v), ← norm_smul, ← map_smul,
      NormedSpace.norm_smul_normalize, sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg _)]
  have hvol : ((radial n).prod (directionLaw n)) T =
      ENNReal.ofReal (√M.det)⁻¹ * volume K := by
    rw [← polar_map hn, Measure.map_apply (polar_measurable n) hT, he,
      ← Measure.map_apply hc.measurable measurableSet_closedBall,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd, Measure.smul_apply,
      smul_eq_mul, hdet, Real.sqrt_sq_eq_abs, abs_inv]
  let f (v : E (Fin n)) := (q v) ^ (-(n:ℝ)/2)
  have hpos (v) : 0 ≤ f v := Real.rpow_nonneg (by rw [hq]; positivity) _
  have hsec : ∀ᵐ v ∂directionLaw n, radial n ((fun y => (y, v)) ⁻¹' T) = ENNReal.ofReal (f v * V) := by
    filter_upwards [directionLaw_unit] with v hv
    have hp : 0 < q v := hM.quadForm_pos (by
      intro h
      have he : v = 0 := by rw [← WithLp.toLp_ofLp 2 v, h]; rfl
      simp [he] at hv)
    have hset : (fun y => (y, v)) ⁻¹' T = Iic (1 / q v) := by
      ext y
      exact (le_div_iff₀ hp).symm
    have hf : √(1 / q v)^n = f v := by
      unfold f
      rw [one_div, Real.sqrt_inv, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le,
        neg_div, Real.rpow_neg hp.le]
      ring_nf
    rw [hset, radial_Iic hn (by positivity), hf]
  rw [Measure.prod_apply_symm hT, lintegral_congr_ae hsec] at hvol
  have hnn : 0 ≤ᵐ[directionLaw n] (fun v => f v * V) := ae_of_all _ fun v => mul_nonneg (hpos v) hV.le
  have hi : Integrable (fun v => f v * V) (directionLaw n) := by
    have hm : Measurable f := by
      simp only [f, hq]
      exact (hc.measurable.norm.pow_const 2).pow_const _
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hm.mul_const V).aestronglyMeasurable hnn).mp
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  refine ⟨?_, ?_⟩
  · simpa only [mul_div_cancel_right₀ _ hV.ne'] using hi.div_const V
  · rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hvol
    have hr := congrArg ENNReal.toReal hvol
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), integral_mul_const] at hr
    exact mul_right_cancel₀ hV.ne' hr

end Ellipsoid

section DirectionMoments

open MeasureTheory Real Metric Finset
open scoped InnerProductSpace

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ}

/-- The uniform direction is invariant under orthogonal changes of coordinates. -/
theorem direction_invariant (U : E (Fin n) ≃ₗᵢ[ℝ] E (Fin n))
    {f : E (Fin n) → ℝ} (hf : Measurable f) :
    (∫ w, f (U w) ∂directionLaw n) = ∫ w, f w ∂directionLaw n := by
  let S := closedBall (0 : E (Fin n)) 1
  have hS : U ⁻¹' S = S := by ext v; simp [S]
  have hnorm (v : E (Fin n)) : NormedSpace.normalize (U v) = U (NormedSpace.normalize v) := by
    simp [NormedSpace.normalize]
  have h := U.measurePreserving.setIntegral_preimage_emb U.toMeasurableEquiv.measurableEmbedding
    (fun v => f (NormedSpace.normalize v)) S
  rw [hS] at h
  simp_rw [hnorm] at h
  unfold directionLaw ProbabilityTheory.cond
  have hf' : Measurable (fun w => f (U w)) := hf.comp U.continuous.measurable
  rw [integral_map (measurable_normalize n).aemeasurable hf'.aestronglyMeasurable,
    integral_map (measurable_normalize n).aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure, integral_smul_measure, h]

private lemma direction_coordinate (i : Fin n) (v : E (Fin n)) (k : ℕ) :
    (∫ w, ⟪v, w⟫_ℝ^(2*k) ∂directionLaw n) =
      (‖v‖^2)^k * ∫ w, w i ^ (2*k) ∂directionLaw n := by
  let u : E (Fin n) := EuclideanSpace.single i ‖v‖
  have hu : ‖u‖ = ‖v‖ := by simp [u]
  let U := Submodule.reflection (Submodule.span ℝ {u-v})ᗮ
  have hU : U u = v := Submodule.reflection_sub hu
  rw [← direction_invariant U (show Measurable (fun w => ⟪v, w⟫_ℝ^(2*k)) by fun_prop)]
  have h (w : E (Fin n)) : ⟪v, U w⟫_ℝ = ‖v‖ * w i := by
    rw [← hU, U.inner_map_map]
    simp [u, EuclideanSpace.inner_single_left]
  simp_rw [h, mul_pow, integral_const_mul, pow_mul]

variable [Nonempty (Fin n)]

private lemma coord_product_integrable (i j : Fin n) (a b : ℕ) :
    Integrable (fun w => (w j)^a * (w i)^b) (directionLaw n) := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [directionLaw_unit] with w hw
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ((PiLp.norm_apply_le w j).trans_eq hw))
    (by positivity) (pow_le_one₀ (norm_nonneg _) ((PiLp.norm_apply_le w i).trans_eq hw))

open Polynomial in
/-- Compare the quadratic terms of the moment of `w i + t * w j` and
the rotated expression `(1 + t²)^(k+1)` times the moment of `w i`. -/
private lemma mixed_coordinate {i j : Fin n} (hij : j ≠ i) (k : ℕ) :
    (2 * (k : ℝ) + 1) * (∫ w, w j ^ 2 * w i ^ (2*k) ∂directionLaw n) =
      ∫ w, w i ^ (2*(k+1)) ∂directionLaw n := by
  let N := 2*(k+1)
  let a := ∫ w, w i ^ N ∂directionLaw n
  let c := fun l => (∫ w, w j ^ l * w i ^ (N-l) ∂directionLaw n) * (N.choose l : ℝ)
  let P := ∑ l ∈ range (N+1), C (c l) * X^l
  let Q := ∑ l ∈ range (k+2), C ((Nat.choose (k+1) l : ℝ) * a) * X^(2*l)
  have hp : P = Q := by
    apply Polynomial.funext
    intro t
    let u := EuclideanSpace.single i (1 : ℝ) + t • EuclideanSpace.single j (1 : ℝ)
    have hu : ‖u‖^2 = t^2 + 1 := by
      unfold u
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul]
      simp [EuclideanSpace.inner_single_left, Ne.symm hij, add_comm]
    calc
      _ = ∫ w, ⟪u,w⟫_ℝ^N ∂directionLaw n := by
        have he (w : E (Fin n)) : ⟪u,w⟫_ℝ = t * w j + w i := by
          unfold u
          rw [inner_add_left, real_inner_smul_left]
          simp [EuclideanSpace.inner_single_left, add_comm]
        simp_rw [he, add_pow, mul_pow]
        unfold P
        rw [integral_finsetSum, eval_finsetSum]
        · refine sum_congr rfl fun l _ => ?_
          rw [eval_mul, eval_C, eval_pow, eval_X, integral_mul_const]
          simp_rw [mul_assoc (t^l), integral_const_mul]
          unfold c
          ring
        · intro l _
          simp_rw [mul_assoc (t^l) _ ((_)^_)]
          exact ((coord_product_integrable i j l (N-l)).const_mul _).mul_const _
      _ = (t^2 + 1)^(k+1) * a := (direction_coordinate i u (k+1)).trans (by rw [hu])
      _ = _ := by
        unfold Q
        rw [add_pow, sum_mul, eval_finsetSum]
        refine sum_congr rfl fun l _ => ?_
        rw [eval_mul, eval_C, eval_pow, eval_X, one_pow, pow_mul]
        ring
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 2) hp
  unfold P Q at hcoeff
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hcoeff
  rw [sum_eq_single_of_mem 2 (mem_range.mpr (by unfold N; omega)),
    sum_eq_single_of_mem 1 (mem_range.mpr (by omega))] at hcoeff
  · unfold c N a at hcoeff
    rw [if_pos rfl, if_pos (by decide), Nat.cast_choose_two, Nat.choose_one_right,
      show 2 * (k+1) - 2 = 2*k by omega] at hcoeff
    push_cast at hcoeff
    apply mul_left_cancel₀ (show (k : ℝ) + 1 ≠ 0 by positivity)
    linarith only [hcoeff]
  · intro l _ hne
    rw [if_neg (by omega)]
  · intro l _ hne
    rw [if_neg (Ne.symm hne)]

private lemma coord_recursion (i : Fin n) (k : ℕ) :
    (∫ w, w i ^ (2*(k+1)) ∂directionLaw n) =
      (∫ w, w i ^ (2*k) ∂directionLaw n) * ((2*(k:ℝ)+1) / (n + 2*(k:ℝ))) := by
  let m : ℝ := ∫ w, w i ^ (2*(k+1)) ∂directionLaw n
  have he (j : Fin n) :
      (2*(k:ℝ)+1) * (∫ w, w j ^ 2 * w i ^ (2*k) ∂directionLaw n) =
        m + if i = j then 2*(k:ℝ)*m else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      simp_rw [← pow_add, show 2 + 2*k = 2*(k+1) by omega]
      unfold m
      ring
    · rw [if_neg hij, add_zero]
      exact mixed_coordinate (Ne.symm hij) k
  have h := sum_congr (s₁ := univ) rfl (fun j _ => he j)
  rw [← mul_sum, ← integral_finsetSum univ (fun j _ => coord_product_integrable i j 2 (2*k)),
    sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [sum_ite_eq, mem_univ, if_true] at h
  have hm : (∫ w, ∑ j, w j ^ 2 * w i ^ (2*k) ∂directionLaw n) =
      ∫ w, w i ^ (2*k) ∂directionLaw n := by
    refine integral_congr_ae ?_
    filter_upwards [directionLaw_unit] with w hw
    have hw' := EuclideanSpace.norm_toLp_sq_eq_sum_sq w.ofLp
    rw [WithLp.toLp_ofLp, hw, one_pow] at hw'
    rw [← sum_mul, ← hw', one_mul]
  rw [hm] at h
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr inferInstance
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  unfold m at h
  linarith only [h]

/-- Even moments of a projection of a uniformly distributed direction. -/
theorem direction_moment (v : E (Fin n)) (k : ℕ) :
    (∫ w, ⟪v,w⟫_ℝ^(2*k) ∂directionLaw n) =
      (‖v‖^2)^k * ∏ i ∈ range k, ((2*(i:ℝ)+1) / (n + 2*(i:ℝ))) := by
  let i : Fin n := Classical.arbitrary _
  rw [direction_coordinate i]
  congr 1
  induction k with
  | zero => simp
  | succ k ih => rw [coord_recursion, ih, prod_range_succ]

end DirectionMoments

end SubGaussian.UpperTails
