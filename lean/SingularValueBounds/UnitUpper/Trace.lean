import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import SingularValueBounds.UnitUpper.SphericalMoments
import SingularValueBounds.UnitUpper.TiltedRows

/-! # Cancellation and clipping in the trace estimate -/

namespace SubGaussian.UpperTails

section AxisKernel

open MeasureTheory Finset Filter Real
open scoped Topology RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} (i : Fin n)

noncomputable def axisSq (v : E (Fin n)) := (v i) ^ 2

noncomputable def axisMoment (j : ℕ) := ∫ v, axisSq i v ^ j ∂directionLaw n

lemma axis_bounds : ∀ᵐ v ∂directionLaw n, 0 ≤ axisSq i v ∧ axisSq i v ≤ 1 := by
  have : Nonempty (Fin n) := ⟨i⟩
  filter_upwards [directionLaw_unit] with v hv
  refine ⟨sq_nonneg _, ?_⟩
  rw [axisSq, ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) ((PiLp.norm_apply_le v i).trans_eq hv)

lemma axis_integrable (j : ℕ) : Integrable (fun v => axisSq i v ^ j) (directionLaw n) := by
  refine Integrable.of_bound (by unfold axisSq; fun_prop) 1 ?_
  filter_upwards [axis_bounds i] with v hv
  rw [norm_of_nonneg (pow_nonneg hv.1 _)]
  exact pow_le_one₀ hv.1 hv.2

@[simp] lemma axisMoment_zero : axisMoment i 0 = 1 := by simp [axisMoment]

lemma axisMoment_succ (j : ℕ) :
    axisMoment i (j+1) = axisMoment i j * ((2*(j:ℝ)+1)/(n+2*(j:ℝ))) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have h (k : ℕ) : axisMoment i k =
      ∏ l ∈ range k, ((2*(l:ℝ)+1) / (n+2*(l:ℝ))) := by
    simpa [axisMoment, axisSq, pow_mul, EuclideanSpace.inner_single_left] using
      direction_moment (EuclideanSpace.single i (1:ℝ)) k
  rw [h, h, prod_range_succ]

lemma axisMoment_pos (j : ℕ) : 0 < axisMoment i j := by
  have hn := i.isLt
  have : 0 < n := by omega
  induction j with
  | zero => simp
  | succ j ih => rw [axisMoment_succ]; positivity

private noncomputable def tailMoment (j : ℕ) :=
  (n - 2 + 2*(j:ℝ)) / (n-3) * axisMoment i j

variable (hn : 6 ≤ n)
include hn

private lemma tailMoment_step (j : ℕ) :
    tailMoment i j - tailMoment i (j+1) = axisMoment i j := by
  have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) - 3 := by linarith
  unfold tailMoment
  rw [axisMoment_succ]
  push_cast
  field_simp
  ring

private lemma tailMoment_tendsto : Tendsto (tailMoment i) atTop (𝓝 0) := by
  have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) - 3 := by linarith
  have h (j : ℕ) : 0 ≤ tailMoment i j ∧ tailMoment i j ≤ 2 / ((j:ℝ)+1) := by
    have hj := axisMoment_pos i j
    have hx : 0 < (n:ℝ) - 2 + 2*(j:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    refine ⟨by unfold tailMoment; positivity, ?_⟩
    induction j with
    | zero =>
      rw [tailMoment, axisMoment_zero]
      push_cast
      field_simp
      linarith
    | succ j ih =>
      have hpos : 0 < (n:ℝ) - 2 + 2*(j:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hs := (tailMoment_step i hn j)
      have hj' := axisMoment_pos i j
      have hstep : tailMoment i (j+1) * ((j:ℝ)+1+1) ≤ tailMoment i j * ((j:ℝ)+1) := by
        rw [show tailMoment i (j+1) = tailMoment i j - axisMoment i j by linarith only [hs]]
        unfold tailMoment
        field_simp
        nlinarith only [hnr, Nat.cast_nonneg (α := ℝ) j]
      rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ (by positivity)]
      exact hstep.trans ((le_div_iff₀ (by positivity)).mp (ih hj' hpos))
  exact squeeze_zero (fun j => (h j).1) (fun j => (h j).2)
    ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop 2)

/-- Sum the geometric tail before integrating. The subtraction of successive
tails is just the recurrence for the even moments of one coordinate. -/
private lemma integral_tail (j : ℕ) :
    Integrable (fun v => ∑' k : ℕ, axisSq i v ^ (k+j)) (directionLaw n) ∧
    (∫ v, ∑' k : ℕ, axisSq i v ^ (k+j) ∂directionLaw n) = tailMoment i j := by
  have h : HasSum (fun k => axisMoment i (k+j)) (tailMoment i j) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => (axisMoment_pos i (k+j)).le)]
    have he (K : ℕ) : ∑ k ∈ range K, axisMoment i (k+j) = tailMoment i j - tailMoment i (K+j) := by
      simpa only [zero_add, Nat.add_right_comm _ 1 j, tailMoment_step i hn] using
        sum_range_sub' (fun k => tailMoment i (k+j)) K
    simp_rw [he]
    simpa only [sub_zero, Function.comp_apply] using ((tailMoment_tendsto i hn).comp
      (tendsto_add_atTop_nat j)).const_sub (tailMoment i j)
  have hsum := hasSum_integral_of_summable_integral_norm (fun k => axis_integrable i (k+j)) (by
    have hp (v : E (Fin n)) (k : ℕ) : 0 ≤ axisSq i v ^ k := pow_nonneg (sq_nonneg _) k
    simp only [norm_of_nonneg (hp _ _)]
    exact h.summable)
  have he := hsum.unique h
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < tailMoment i j :=
    mul_pos (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)) (axisMoment_pos i j)
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne hp.ne'), he⟩

/-- Positive kernel for the radial comparison, expanded so that it is
defined and nonnegative even at the two exceptional directions U = 1. -/
noncomputable def axisKernel (b : ℝ) (v : E (Fin n)) : ℝ :=
  let U := axisSq i v
  1 + ((n:ℝ) - 3 - b) * U + (n - 3) * U^2 + (n - 3) * ∑' k : ℕ, U^(k+3)

lemma axisKernel_nonneg {b : ℝ} (hb : b ≤ n) (v : E (Fin n)) : 0 ≤ axisKernel i b v := by
  have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 ≤ axisSq i v := sq_nonneg _
  have ht : 0 ≤ ∑' k : ℕ, axisSq i v ^ (k+3) := tsum_nonneg fun _ => pow_nonneg hu _
  unfold axisKernel
  dsimp only
  refine add_nonneg ?_ (mul_nonneg (by linarith) ht)
  linarith only [sq_nonneg (2 * axisSq i v - 1), sq_nonneg (axisSq i v - 1),
    mul_le_mul_of_nonneg_right hb hu,
    mul_le_mul_of_nonneg_right hnr (sq_nonneg (axisSq i v))]

/-- These moments give the same cancellation as integrating by parts
against the density of the squared first coordinate. -/
theorem axisKernel_moment (b : ℝ) (j : ℕ) :
    Integrable (fun v => axisSq i v ^ j * axisKernel i b v) (directionLaw n) ∧
    (∫ v, axisSq i v ^ j * axisKernel i b v ∂directionLaw n) =
      2 * ((j:ℝ)+1) * axisMoment i j - b * axisMoment i (j+1) := by
  have he (v : E (Fin n)) : axisSq i v ^ j * axisKernel i b v =
      axisSq i v ^ j + ((n:ℝ)-3-b) * axisSq i v ^ (j+1) +
        (n-3) * axisSq i v ^ (j+2) + (n-3) * ∑' k : ℕ, axisSq i v ^ (k+(j+3)) := by
    have ht : (∑' k : ℕ, axisSq i v ^ (k+(j+3))) =
        axisSq i v ^ j * ∑' k : ℕ, axisSq i v ^ (k+3) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k => by rw [← pow_add]; congr 1; omega
    rw [ht]
    simp only [axisKernel, pow_add]
    ring
  simp_rw [he]
  have hi := (integral_tail i hn (j+3)).1.const_mul ((n:ℝ)-3)
  have h1 := (axis_integrable i (j+1)).const_mul ((n:ℝ)-3-b)
  have h2 := (axis_integrable i (j+2)).const_mul ((n:ℝ)-3)
  have h0 := axis_integrable i j
  refine ⟨((h0.fun_add h1).fun_add h2).fun_add hi, ?_⟩
  rw [integral_add ((h0.fun_add h1).fun_add h2) hi, integral_add (h0.fun_add h1) h2,
    integral_add h0 h1, integral_const_mul, integral_const_mul, integral_const_mul,
    (integral_tail i hn (j+3)).2]
  change axisMoment i j + ((n:ℝ)-3-b) * axisMoment i (j+1) +
    (n-3) * axisMoment i (j+2) + (n-3) * tailMoment i (j+3) = _
  have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub : 0 < (n:ℝ) - 3 := by linarith
  have htail : ((n:ℝ)-3) * tailMoment i (j+1) = (2*j+1:ℝ) * axisMoment i j := by
    rw [tailMoment, axisMoment_succ]
    push_cast
    field_simp
    ring
  linarith only [htail,
    congrArg (fun x => ((n:ℝ)-3)*x) (tailMoment_step i hn (j+1)),
    congrArg (fun x => ((n:ℝ)-3)*x) (tailMoment_step i hn (j+2))]

lemma axisKernel_integrable (b : ℝ) : Integrable (axisKernel i b) (directionLaw n) := by
  simpa using (axisKernel_moment i hn b 0).1

end AxisKernel

section AxisAverage

open MeasureTheory ProbabilityTheory NLAlib Real
open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Fin n → ℝ} {β : ℝ}

noncomputable def axisAverage (i : Fin n) (β x : ℝ) : ℝ :=
  ∫ v, exp (β * x / 2 * axisSq i v) ∂directionLaw n

theorem axisAverage_mono (i : Fin n) (hβ : 0 ≤ β) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : axisAverage i β x ≤ axisAverage i β y := by
  have hy := hx.trans hxy
  have hi : Integrable (fun v => exp (β * y / 2 * axisSq i v)) (directionLaw n) := by
    refine Integrable.of_bound (by unfold axisSq; fun_prop) (exp (β * y / 2)) ?_
    filter_upwards [axis_bounds i] with v hv
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    exact mul_le_of_le_one_right (by positivity) hv.2
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le) hi ?_
  filter_upwards [axis_bounds i] with v hv
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hβ) (by norm_num)) hv.1)

/-- Rotate a fixed vector to the chosen coordinate axis. -/
theorem axis_rotation (i : Fin n) (x : Fin n → ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ v, f ((v.ofLp ⬝ᵥ x)^2) ∂directionLaw n) =
      ∫ v, f (‖WithLp.toLp 2 x‖^2 * axisSq i v) ∂directionLaw n := by
  let y := WithLp.toLp 2 x
  let z := EuclideanSpace.single i ‖y‖
  let U := Submodule.reflection (Submodule.span ℝ {z-y})ᗮ
  have hU : U z = y := Submodule.reflection_sub (by simp [z])
  have h (v : E (Fin n)) : v.ofLp ⬝ᵥ x = ⟪y, v⟫ := by
    unfold y
    rw [← WithLp.toLp_ofLp 2 v, EuclideanSpace.inner_toLp_toLp, star_trivial]
  simp_rw [h]
  rw [← direction_invariant U (f := fun v => f (⟪y,v⟫^2)) (hf.comp
    (show Measurable (fun v : E (Fin n) => ⟪y, v⟫ ^ 2) by fun_prop))]
  apply integral_congr_ae
  filter_upwards [] with v
  have he : ⟪y, U v⟫ = ‖y‖ * v i := by
    rw [← hU, U.inner_map_map]
    simp [z, EuclideanSpace.inner_single_left]
  rw [he, mul_pow]
  rfl

private lemma row_norm_control (v : E (Fin n)) (hv : ‖v‖ = 1) (x : Fin n → ℝ) :
    (v.ofLp ⬝ᵥ x)^2 ≤ ‖WithLp.toLp 2 x‖^2 := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 x) v
  rw [hv, mul_one, ← WithLp.toLp_ofLp 2 v, EuclideanSpace.inner_toLp_toLp, star_trivial] at h
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

theorem axis_swap (hsg : IsSubgaussianVector a 1 μ) (hβ : 0 ≤ β) (i : Fin n)
    {F : Ω → ℝ} (hF : AEMeasurable F μ)
    (hi : Integrable (fun ω => F ω * exp (β * ‖WithLp.toLp 2 (a ω)‖^2 / 2)) μ) :
    let H := fun ω => axisAverage i β (‖WithLp.toLp 2 (a ω)‖^2)
    Integrable (fun ω => F ω * H ω) μ ∧
      (∫ v, ∫ ω, F ω * exp (rowLambda a β v ω) ∂μ ∂directionLaw n) =
        ∫ ω, F ω * H ω ∂μ := by
  intro H
  let f (ω : Ω) (v : E (Fin n)) := F ω * exp (rowLambda a β v ω)
  let ν := directionLaw n
  have hz : AEMeasurable (fun p : Ω × E (Fin n) => p.2.ofLp ⬝ᵥ a p.1) (μ.prod ν) := by
    unfold dotProduct
    refine Finset.aemeasurable_fun_sum _ fun j _ => ?_
    have hv : Measurable (fun v : E (Fin n) => v j) := by fun_prop
    exact (hv.comp measurable_snd).aemeasurable.mul (hsg.memLp_apply j 2).aemeasurable.comp_fst
  have hprod : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine (hi.comp_fst ν).mono ?_ ?_
    · exact (hF.comp_fst.mul (Real.measurable_exp.comp_aemeasurable
        (((hz.pow_const 2).const_mul β).div_const 2))).aestronglyMeasurable
    · have : Nonempty (Fin n) := ⟨i⟩
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (directionLaw_unit (n := n))] with p hp
      simp only [Function.uncurry, f, rowLambda, norm_mul, norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (row_norm_control p.2 hp _) hβ) (by norm_num))) (norm_nonneg _)
  have he (ω) : (∫ v, f ω v ∂ν) = F ω * H ω := by
    have h := axis_rotation i (a ω) (f := fun t => exp (β * t / 2)) (by fun_prop)
    unfold f rowLambda H axisAverage ν
    rw [integral_const_mul, h]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with v
    ring_nf
  simp_rw [← he]
  exact ⟨hprod.integral_prod_left, (integral_integral_swap hprod).symm⟩

theorem radial_row_data (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hβ : 0 < β) (hβ' : β < 1) (i : Fin n) :
    let Z := fun ω => ‖WithLp.toLp 2 (a ω)‖^2
    let H := fun ω => axisAverage i β (Z ω)
    let ν := directionLaw n
    Integrable H μ ∧ Integrable (fun ω => (Z ω - n) * H ω) μ ∧
    (∫ v, rowFactor μ a β v ∂ν) = √(1-β) * (∫ ω, H ω ∂μ) ∧
    (∫ v, rowTraceShift μ a β v ∂ν) = √(1-β) * (∫ ω, (Z ω - n) * H ω ∂μ) ∧
    0 ≤ (∫ v, rowTraceShift μ a β v ∂ν) ∧
    Integrable (fun ω => Z ω * exp (β * Z ω / 2)) μ := by
  intro Z H ν
  have hI : Integrable Z μ := by
    simpa only [Matrix.one_mulVec] using
      hiso.integrable_norm_mulVec_sq (1 : Matrix (Fin n) (Fin n) ℝ)
  have hmean : (∫ ω, Z ω ∂μ) = n := by simpa only [Fintype.card_fin] using hiso.integral_norm_sq
  have hmem : β / 2 ∈ interior (integrableExpSet Z μ) := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Iio_mem_nhds (show β/2 < 1/2 by linarith)) ?_)
    intro y hy
    exact hsg.integrable_exp_mul_norm_sq (by rw [NNReal.coe_one]; linarith [Set.mem_Iio.mp hy])
  have he : Integrable (fun ω => exp (β * Z ω / 2)) μ := by
    simpa only [div_mul_eq_mul_div, pow_zero, one_mul] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 0
  have he' : Integrable (fun ω => Z ω * exp (β * Z ω / 2)) μ := by
    simpa only [div_mul_eq_mul_div, pow_one] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 1
  have hδ : Integrable (fun ω => Z ω - n) μ := hI.sub (integrable_const _)
  have hi : Integrable (fun ω => (Z ω - n) * exp (β * Z ω / 2)) μ := by
    simp_rw [sub_mul]
    exact he'.sub (he.const_mul _)
  have h₁ := axis_swap hsg hβ.le i (F := fun _ => 1) aemeasurable_const (he.const_mul 1)
  simp only [one_mul] at h₁
  obtain ⟨h₂, hshift⟩ := axis_swap hsg hβ.le i hδ.aemeasurable hi
  have heq : (∫ v, rowTraceShift μ a β v ∂ν) = √(1-β) * (∫ ω, (Z ω - n) * H ω ∂μ) := by
    unfold rowTraceShift
    rw [integral_const_mul]
    exact congrArg (√(1-β) * ·) hshift
  refine ⟨h₁.1, h₂, ?_, heq, ?_, he'⟩
  · unfold rowFactor
    rw [integral_const_mul]
    exact congrArg (√(1-β) * ·) h₁.2
  rw [heq]
  apply mul_nonneg (sqrt_nonneg _)
  let c := axisAverage i β n
  have hzero : (∫ ω, (Z ω - n) * c ∂μ) = 0 := by
    rw [integral_mul_const, integral_sub hI (integrable_const _), hmean, integral_const,
      probReal_univ, one_smul, sub_self, zero_mul]
  refine hzero.symm.trans_le (integral_mono (hδ.mul_const c) h₂ fun ω => ?_)
  rcases le_total (Z ω) n with h | h
  · exact mul_le_mul_of_nonpos_left (axisAverage_mono i hβ.le (sq_nonneg _) h) (sub_nonpos.mpr h)
  · exact mul_le_mul_of_nonneg_left (axisAverage_mono i hβ.le (Nat.cast_nonneg _) h) (sub_nonneg.mpr h)

end AxisAverage

section AxisTransform

open MeasureTheory Finset Real

local notation "E" => EuclideanSpace ℝ

variable {n : ℕ} {i : Fin n} {b : ℝ}

/-- Difference quotient at zero, with the first coefficient as its value at zero. -/
noncomputable def axisQuot (F : ℝ → ℝ) (a₁ t : ℝ) : ℝ :=
  if t = 0 then a₁ else (F t - 1) / t

private lemma average_series {a : ℕ → ℝ} {F : ℝ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, HasSum (fun j => a j * t^j) (F t))
    {K : E (Fin n) → ℝ} (hk : Integrable K (directionLaw n)) (hk₀ : ∀ v, 0 ≤ K v) :
    HasSum (fun j => a j * ∫ v, axisSq i v ^ j * K v ∂directionLaw n)
      (∫ v, F (axisSq i v) * K v ∂directionLaw n) := by
  have hs : HasSum a (F 1) := by simpa using hf 1 ⟨zero_le_one, le_rfl⟩
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence (fun j v => a j * K v)
    (fun j => ((by unfold axisSq; fun_prop : AEStronglyMeasurable
      (fun v => axisSq i v ^ j) (directionLaw n)).mul hk.1).const_mul _) ?_
    (ae_of_all _ fun v => (hs.mul_right (K v)).summable) ?_ ?_
  · intro j
    filter_upwards [axis_bounds i] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (ha j) (mul_nonneg (pow_nonneg hv.1 _) (hk₀ v)))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hk₀ v) (pow_le_one₀ hv.1 hv.2)) (ha j)
  · simp_rw [fun v => (hs.mul_right (K v)).tsum_eq]
    exact hk.const_mul _
  · filter_upwards [axis_bounds i] with v hv
    exact ((hf (axisSq i v) hv).mul_right (K v)).congr_fun fun j => (mul_assoc _ _ _).symm

private lemma transform_series (hn : 6 ≤ n) (hb : b ≤ n)
    {a : ℕ → ℝ} {F : ℝ → ℝ} (ha : ∀ j, 0 ≤ a j) (ha₀ : a 0 = 1)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, HasSum (fun j => a j * t^j) (F t)) :
    HasSum (fun j => a (j+1) *
      (2 * ((j:ℝ)+1) * axisMoment i j - b * axisMoment i (j+1)))
      (∫ v, axisQuot F (a 1) (axisSq i v) * axisKernel i b v ∂directionLaw n) := by
  have hq (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasSum (fun j => a (j+1) * t ^ j) (axisQuot F (a 1) t) := by
    unfold axisQuot
    split
    · rename_i h
      subst t
      simpa using hasSum_single (f := fun j : ℕ => a (j+1) * (0:ℝ)^j) 0
        (fun j hj => by rw [zero_pow hj, mul_zero])
    · rename_i h
      have hs := (hasSum_nat_add_iff' 1).mpr (hf t ht)
      simp only [sum_range_one, ha₀, pow_zero, mul_one] at hs
      exact (hs.div_const t).congr_fun fun j => by rw [pow_succ]; field_simp
  simp_rw [← (axisKernel_moment i hn b _).2]
  exact average_series (fun j => ha (j+1)) hq
    (axisKernel_integrable i hn b) (axisKernel_nonneg i hn hb)

/-- The kernel reproduces a factor linear in the squared row norm by
shifting the exponential series one term. -/
theorem axis_exp_transform (hn : 6 ≤ n) (hb : b ≤ n) {y : ℝ} (hy : 0 ≤ y) (i : Fin n) :
    (∫ v, axisQuot (fun t => exp (y*t)) y (axisSq i v) * axisKernel i b v ∂directionLaw n) =
      (2*y - b) * (∫ v, exp (y * axisSq i v) ∂directionLaw n) + b := by
  let a (j : ℕ) := y^j / j.factorial
  have ha (j) : 0 ≤ a j := by unfold a; positivity
  have ha₀ : a 0 = 1 := by simp [a]
  have hf (t : ℝ) (_ht : t ∈ Set.Icc (0:ℝ) 1) : HasSum (fun j => a j * t^j) (exp (y*t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (y*t)).congr_fun fun j => by
      rw [mul_pow, div_mul_eq_mul_div]
  have hs : HasSum (fun j => a j * axisMoment i j)
      (∫ v, exp (y * axisSq i v) ∂directionLaw n) := by
    simpa only [axisMoment, mul_one] using
      average_series (i := i) ha hf (integrable_const (1:ℝ)) (fun _ => zero_le_one)
  have hs' := (hasSum_nat_add_iff' 1).mpr hs
  simp only [sum_range_one, ha₀, axisMoment_zero, mul_one] at hs'
  have h := transform_series (i := i) hn hb ha ha₀ hf
  rw [show a 1 = y by simp [a]] at h
  refine h.unique ?_
  convert! (hs.mul_left (2*y)).sub (hs'.mul_left b) using 1
  · funext j
    have he : a (j+1) * ((j:ℝ)+1) = y * a j := by
      unfold a
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    linarith only [congrArg (fun z => 2*z*axisMoment i j) he]
  · ring

private lemma binomial_moment (i : Fin n) (j : ℕ) :
    Ring.multichoose ((n:ℝ)/2) j * axisMoment i j = Ring.multichoose (1/2:ℝ) j := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  induction j with
  | zero => simp
  | succ j ih =>
    rw [multichoose_succ, axisMoment_succ, multichoose_succ (1/2:ℝ), ← ih]
    field_simp
    ring

private lemma binomial_shift (j : ℕ) :
    2 * ((j:ℝ)+1) * Ring.multichoose (1/2:ℝ) (j+1) = Ring.multichoose (3/2:ℝ) j := by
  induction j with
  | zero => norm_num [multichoose_succ]
  | succ j ih =>
    rw [multichoose_succ, multichoose_succ (3/2:ℝ), ← ih]
    push_cast
    field_simp
    ring

/-- The kernel integral for the Gaussian radial MGF is an explicit binomial
series. This is the reference value in the cancellation estimate. -/
theorem axis_binomial_transform (hn : 6 ≤ n) (hb : b ≤ n) {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (i : Fin n) :
    (∫ v, axisQuot (fun t => (1-β*t)^(-((n:ℝ)/2))) (β*n/2) (axisSq i v) *
      axisKernel i b v ∂directionLaw n) =
      (β*n-b) * (1-β)^(-(1/2:ℝ)) + β^2 * (1-β)^(-(3/2:ℝ)) + b := by
  let a (j : ℕ) := Ring.multichoose ((n:ℝ)/2) j * β^j
  have ha (j) : 0 ≤ a j :=
    mul_nonneg (multichoose_nonneg (by positivity) _) (by positivity)
  have ha₀ : a 0 = 1 := by simp [a]
  have hf (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasSum (fun j => a j * t^j) ((1-β*t)^(-((n:ℝ)/2))) := by
    refine (negative_binomial _ (mul_nonneg hβ ht.1)
      ((mul_le_of_le_one_right hβ ht.2).trans_lt hβ')).congr_fun ?_
    intro j
    rw [mul_pow, ← mul_assoc]
  have h := transform_series (i := i) hn hb ha ha₀ hf
  rw [show a 1 = β*n/2 by simp [a]; ring] at h
  let c (j : ℕ) := Ring.multichoose (1/2:ℝ) j * β^j
  have hs : HasSum c ((1-β)^(-(1/2:ℝ))) := negative_binomial _ hβ hβ'
  have hd : HasSum (fun j : ℕ => 2 * (j:ℝ) * c j) (β * (1-β)^(-(3/2:ℝ))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    refine ((negative_binomial (3/2) hβ hβ').mul_left β).congr_fun fun j => ?_
    unfold c
    rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, binomial_shift, pow_succ]
    ring
  have hs' := (hasSum_nat_add_iff' 1).mpr hs
  rw [sum_range_one, show c 0 = 1 by simp [c]] at hs'
  refine h.unique ?_
  convert! (((hs.mul_left (n:ℝ)).add hd).mul_left β).sub (hs'.mul_left b) using 1
  · funext j
    have he (k : ℕ) : a k * axisMoment i k = c k := by
      unfold a c
      rw [mul_right_comm, binomial_moment]
    have he' : a (j+1) * (2 * ((j:ℝ) + 1)) = β * ((n:ℝ)+2*j) * a j := by
      unfold a
      rw [multichoose_succ, pow_succ]
      field_simp
    rw [← he j, ← he (j+1)]
    linarith only [congrArg (fun z => z * axisMoment i j) he']
  · ring

end AxisTransform

section AxisComparison

open MeasureTheory Real Set

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {b β : ℝ}

private lemma quot_nonneg {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 ≤ axisQuot (fun u => exp (y*u)) y t := by
  unfold axisQuot
  split
  · exact hy
  · exact div_nonneg (sub_nonneg.mpr (one_le_exp (mul_nonneg hy ht))) ht

private lemma quot_bound {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    axisQuot (fun u => exp (y*u)) y t ≤ y * exp y := by
  unfold axisQuot
  split
  · exact le_mul_of_one_le_right hy (one_le_exp hy)
  · rename_i h
    rw [div_le_iff₀ (lt_of_le_of_ne ht (Ne.symm h))]
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(y*t))) (exp_pos (y*t)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at he
    linarith only [he, mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_of_le_one_right hy ht')) (mul_nonneg hy ht)]

private lemma binomial_integrable (i : Fin n) (hn : 6 ≤ n) (hb : b ≤ n)
    (hβ : 0 < β) (hβ' : β < 1) :
    Integrable (fun v => axisQuot (fun t => (1-β*t)^(-((n:ℝ)/2))) (β*n/2) (axisSq i v) *
      axisKernel i b v) (directionLaw n) := by
  apply Integrable.of_integral_ne_zero
  rw [axis_binomial_transform hn hb hβ.le hβ' i]
  have hp := sub_pos.mpr hβ'
  have h0 : (1-β)^(-(1/2:ℝ)) = (√(1-β))⁻¹ := by rw [rpow_neg hp.le, sqrt_eq_rpow]
  have h1 : 1 ≤ (√(1-β))⁻¹ := one_le_inv₀ (sqrt_pos.mpr hp) |>.mpr
    (sqrt_le_one.mpr (by linarith))
  have h2 : (1-β) * (√(1-β))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (sqrt_pos.mpr hp), Real.le_sqrt hp.le hp.le]
    nlinarith
  rw [h0]
  have h3 : 0 < β^2 * (1-β)^(-(3/2:ℝ)) := by positivity
  apply ne_of_gt
  linarith only [h3, mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]

/-- Compare the signed radial average with its Gaussian value. The kernel
absorbs the linear factor before the MGF comparison, so only nonnegative
weights are applied to the differences of the two MGFs. -/
theorem axis_comparison (i : Fin n) (hn : 6 ≤ n) (hb : b ≤ n)
    (hβ : 0 < β) (hβ' : β < 1) {Z : Ω → ℝ}
    (hZ : ∀ ω, 0 ≤ Z ω) (hI : Integrable Z μ) (hmean : (∫ ω, Z ω ∂μ) = n)
    (hZexp : Integrable (fun ω => Z ω * exp (β * Z ω / 2)) μ)
    (hmgf : ∀ t ∈ Set.Icc (0:ℝ) 1,
      Integrable (fun ω => exp (β * Z ω / 2 * t)) μ ∧
      (∫ ω, exp (β * Z ω / 2 * t) ∂μ) ≤ (1 - β*t)^(-((n:ℝ)/2))) :
    let H := fun x => ∫ v, exp (β * x / 2 * axisSq i v) ∂directionLaw n
    (∫ ω, (β * Z ω - b) * H (Z ω) + b ∂μ) ≤
      (β*n-b) * (1-β)^(-(1/2:ℝ)) + β^2 * (1-β)^(-(3/2:ℝ)) + b := by
  intro H
  let ν := directionLaw n
  let Q (x t : ℝ) := axisQuot (fun u => exp (β*x/2*u)) (β*x/2) t
  let f (ω : Ω) (v : E (Fin n)) := Q (Z ω) (axisSq i v) * axisKernel i b v
  have hq : Measurable (Function.uncurry Q) := by
    change Measurable (fun p : ℝ × ℝ => Q p.1 p.2)
    unfold Q axisQuot
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) (by fun_prop)
      (by fun_prop)
  have haxis : Measurable (axisSq i) := by unfold axisSq; fun_prop
  have hk := axisKernel_integrable i hn b
  have hprod : Integrable (Function.uncurry f) (μ.prod ν) := by
    have hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν) := by
      have hzm : AEMeasurable (fun p : Ω × E (Fin n) => (Z p.1, axisSq i p.2)) (μ.prod ν) :=
        hI.aemeasurable.comp_fst.prodMk (haxis.comp measurable_snd).aemeasurable
      exact ((hq.comp_aemeasurable hzm).mul hk.aemeasurable.comp_snd).aestronglyMeasurable
    refine ((hZexp.const_mul (β/2)).mul_prod hk).mono_nonneg hm
      (ae_of_all _ fun p => mul_nonneg (quot_nonneg (by have := hZ p.1; positivity)
        (sq_nonneg _)) (axisKernel_nonneg i hn hb p.2)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (axis_bounds i)] with p hv
    change Q (Z p.1) (axisSq i p.2) * _ ≤ _
    have hy : 0 ≤ β * Z p.1 / 2 := by have := hZ p.1; positivity
    exact mul_le_mul_of_nonneg_right ((quot_bound hy hv.1 hv.2).trans_eq (by ring))
      (axisKernel_nonneg i hn hb p.2)
  have hF (ω : Ω) : (β * Z ω - b) * H (Z ω) + b = ∫ v, f ω v ∂ν := by
    have hy : 0 ≤ β * Z ω / 2 := by have := hZ ω; positivity
    have h := axis_exp_transform hn hb hy i
    rw [show 2 * (β * Z ω / 2) = β * Z ω by ring] at h
    exact h.symm
  simp_rw [hF]
  rw [integral_integral_swap hprod, ← axis_binomial_transform hn hb hβ.le hβ' i]
  refine integral_mono_ae hprod.integral_prod_right (binomial_integrable i hn hb hβ hβ') ?_
  filter_upwards [axis_bounds i] with v hv
  change (∫ ω, f ω v ∂μ) ≤ _
  unfold f
  rw [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ (axisKernel_nonneg i hn hb v)
  unfold Q axisQuot
  by_cases h : axisSq i v = 0
  · simp only [if_pos h]
    rw [integral_div, integral_const_mul, hmean]
  · simp only [if_neg h]
    obtain ⟨hint, hle⟩ := hmgf (axisSq i v) hv
    rw [integral_div, integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
    exact div_le_div_of_nonneg_right (sub_le_sub hle le_rfl) hv.1

end AxisComparison

section Clip

open MeasureTheory

/-- Young's inequality bounds the cost of division by c. Completing the
square separately covers the event that the trace is clipped at −3. -/
private lemma clip_pointwise {x c m w y e : ℝ}
    (hc : 0.9 ≤ c) (hc' : c ≤ 1) (hm : 0 ≤ m) (hw : w ≤ 1)
    (he : 0 ≤ e) (hy : y ≤ e) :
    max (x/c - w + y) (-3) ≤
      x - w + (x - m)^2 / 8 + 0.002 * x^2 + 16 * (1-c) + e := by
  have hp : 0 < c := by linarith
  let z := (1-c) / c
  have hz : 125 * z^2 ≤ 16 * (1-c) := by
    unfold z
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h : 125 * (1-c) ≤ 16 * c^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hc')]
  have hx : x/c = x + x*z := by unfold z; field_simp; ring
  apply max_le
  · linarith only [hx, hz, hy, sq_nonneg (x - 250*z), sq_nonneg (x - m)]
  · linarith only [sq_nonneg (x-m+4), hm, hw, he, sq_nonneg x, hc']

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The clipping step only needs the mean cancellation, the variance and
two nonnegative errors. Here F denotes the trace shift divided by k. -/
theorem integral_clipped_trace {F c Y e : Ω → ℝ} {m w : ℝ}
    (hw : w ≤ 1) (hc : Integrable c μ) (hF : MemLp F 2 μ) (he : Integrable e μ)
    (hY : AEMeasurable Y μ) (hc₀ : ∀ᵐ ω ∂μ, 0.9 ≤ c ω ∧ c ω ≤ 1)
    (he₀ : ∀ᵐ ω ∂μ, 0 ≤ e ω ∧ Y ω ≤ e ω)
    (hmean : 0 ≤ ∫ ω, F ω ∂μ)
    (hcancel : m * (∫ ω, (1-c ω) ∂μ) + (∫ ω, F ω ∂μ) ≤ w)
    (hvar : (∫ ω, (F ω - ∫ u, F u ∂μ)^2 ∂μ) ≤ 1.15)
    (hgap : (∫ ω, (1-c ω) ∂μ) ≤ 0.75 / 8000)
    (he' : (∫ ω, e ω ∂μ) ≤ 24 / 8000)
    (hm : 0 ≤ m) :
    let T := fun ω => max (F ω / c ω - w + Y ω) (-3)
    Integrable T μ ∧ m * (∫ ω, (1-c ω) ∂μ) + (∫ ω, T ω ∂μ) ≤ 0.1625 := by
  intro T
  let a := ∫ ω, F ω ∂μ
  have hi := hF.integrable (by norm_num)
  have hi₁ : Integrable (fun ω => F ω - w) μ := hi.sub (integrable_const _)
  have hi₂ : Integrable (fun ω => (F ω - a)^2) μ := (hF.sub (memLp_const a)).integrable_sq
  have hi₃ := hF.integrable_sq
  have hi₄ : Integrable (fun ω => 1-c ω) μ := (integrable_const _).sub hc
  have hgap₀ : 0 ≤ ∫ ω, (1-c ω) ∂μ :=
    integral_nonneg_of_ae (hc₀.mono fun _ h => sub_nonneg.mpr h.2)
  have ha : a ≤ 1 := by
    unfold a
    linarith only [hcancel, hw, mul_nonneg hm hgap₀]
  have hsecond : (∫ ω, F ω^2 ∂μ) ≤ 2.15 := by
    have h (ω) : (F ω - a)^2 = F ω^2 - 2*a*F ω + a^2 := by ring
    change (∫ ω, (F ω - a)^2 ∂μ) ≤ 1.15 at hvar
    simp_rw [h] at hvar
    have hsub : Integrable (fun ω => F ω^2 - 2*a*F ω) μ := hi₃.sub (hi.const_mul _)
    rw [integral_add hsub (integrable_const _), integral_sub hi₃ (hi.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
    unfold a at *
    linarith only [hvar, pow_le_one₀ hmean ha (n := 2)]
  let U := fun ω => F ω - w + (F ω - a)^2 / 8 + 0.002 * F ω^2 + 16 * (1-c ω) + e ω
  have hU : Integrable U μ :=
    (((hi₁.fun_add (hi₂.div_const _)).fun_add (hi₃.const_mul _)).fun_add
      (hi₄.const_mul _)).fun_add he
  have hle : T ≤ᵐ[μ] U := by
    filter_upwards [hc₀, he₀] with ω hc' he'
    exact clip_pointwise hc'.1 hc'.2 hmean hw he'.1 he'.2
  have hT : Integrable T μ := by
    have htm : AEMeasurable T μ :=
      (((hF.aemeasurable.div hc.aemeasurable).sub aemeasurable_const).add hY).max aemeasurable_const
    refine (hU.fun_add (integrable_const 6)).mono' htm.aestronglyMeasurable ?_
    filter_upwards [hle] with ω h
    have hmin : -3 ≤ T ω := le_max_right _ _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine ⟨hT, le_trans (add_le_add le_rfl (integral_mono_ae hT hU hle)) ?_⟩
  unfold U
  rw [integral_add _ he, integral_add _ (hi₄.const_mul _), integral_add _ (hi₃.const_mul _),
    integral_add hi₁ (hi₂.div_const _), integral_sub hi (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_div, integral_const_mul, integral_const_mul]
  · unfold a
    linarith only [hcancel, hvar, hsecond, hgap, he']
  · exact hi₁.fun_add (hi₂.div_const _)
  · exact (hi₁.fun_add (hi₂.div_const _)).fun_add (hi₃.const_mul _)
  · exact ((hi₁.fun_add (hi₂.div_const _)).fun_add (hi₃.const_mul _)).fun_add (hi₄.const_mul _)

end Clip

section TiltAverage

open MeasureTheory ProbabilityTheory NLAlib Real
open scoped Matrix

local notation "E" => EuclideanSpace ℝ
variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Fin n → ℝ} {k t w d : ℝ}

/-- The trace change on the perpendicular space after truncation. -/
noncomputable def clippedTrace (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β k : ℝ)
    (v : E (Fin n)) : ℝ :=
  let Q := 1 - Matrix.vecMulVec v.ofLp v.ofLp
  max ((Q * (tiltedMoment μ a β v - 1)).trace / k) (-3)

private lemma measurable_parallel (hsg : IsSubgaussianVector a 1 μ)
    [Nonempty (Fin n)] {β : ℝ} (hb : β ≤ 1/2) :
    AEMeasurable (fun v => quadForm (tiltedMoment μ a β v) v.ofLp) (directionLaw n) := by
  let ν := directionLaw n
  let z := fun p : E (Fin n) × Ω => p.1.ofLp ⬝ᵥ a p.2
  have hz : AEMeasurable z (ν.prod μ) := by
    unfold z dotProduct
    refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
    have hv : Measurable (fun v : E (Fin n) => v i) := by fun_prop
    exact (hv.comp measurable_fst).aemeasurable.mul (hsg.memLp_apply i 2).aemeasurable.comp_snd
  have he : AEMeasurable (fun p => exp (β * z p ^ 2 / 2)) (ν.prod μ) := by fun_prop
  have hnum := ((hz.pow_const 2).mul he).aestronglyMeasurable.integral_prod_right'
  have hden := he.aestronglyMeasurable.integral_prod_right'
  refine (hnum.aemeasurable.div hden.aemeasurable).congr ?_
  filter_upwards [directionLaw_unit] with v hv
  rw [tilted_quadForm hsg hb hv, integral_tiltedRow]
  rfl

private lemma mean_deficit (hn : 1 ≤ n) (hiso : IsIsotropic a μ)
    (hsg : IsSubgaussianVector a 1 μ) (ht : 0 < t) :
    let c := rowFactor μ a (t/(1+t))
    Integrable c (directionLaw n) ∧
      (∫ v, 1 - c v ∂directionLaw n) ≤ 3/(4*n)*t^2 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hp : 0 ≤ t/(1+t) := by positivity
  have hb : t/(1+t) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hi := (row_factor_average hsg hp hb).1
  have hm := mean_row_factor hn hiso hsg hp hb
  have he : t/(1+t)/(1-t/(1+t)) = t := by field_simp; ring
  rw [he] at hm
  refine ⟨hi, ?_⟩
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  linarith only [hm]

/-- Reduction of the one-row trace estimate to the radial mean cancellation
and the variance of the angular trace shift. -/
theorem tilt_trace_of_radial (hn : 8000 ≤ n) (hk : 0 < k) (hk' : k ≤ 1)
    (hm : (m:ℝ) * k^2 = n) (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hf : let β := k*w/(1+k*w)
          let F := fun v => rowTraceShift μ a β v / k
          let ν := directionLaw n
          MemLp F 2 ν ∧ 0 ≤ (∫ v, F v ∂ν) ∧
            m * (∫ v, 1 - rowFactor μ a β v ∂ν) + (∫ v, F v ∂ν) ≤ w ∧
            (∫ v, (F v - ∫ u, F u ∂ν)^2 ∂ν) ≤ 1.15) :
    let β := k*w/(1+k*w)
    let ν := directionLaw n
    Integrable (rowLoss μ a β) ν ∧ Integrable (clippedTrace μ a β k) ν ∧
      (∫ v, m * rowLoss μ a β v + d * clippedTrace μ a β k v ∂ν) ≤ 0.8 - 0.6*d := by
  intro β ν
  have hn₀ : 1 ≤ n := by omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn₀
  have hnr : (8000:ℝ) ≤ n := by exact_mod_cast hn
  let t := k*w
  have ht : 0 < t := mul_pos hk hw
  have htk : t ≤ k := mul_le_of_le_one_right hk.le hw'
  have ht' : t ≤ 1 := htk.trans hk'
  have hb : 0 ≤ β := by unfold β; positivity
  have hb' : β ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by unfold t at ht'; linarith)
  let c := rowFactor μ a β
  let c' := rowFactor μ a (3/2*t/(1+3/2*t))
  let F := fun v => rowTraceShift μ a β v / k
  let Y := fun v => (1 + t - quadForm (tiltedMoment μ a β v) v.ofLp) / k
  let e := fun v => (14/t * (1-c' v))/k
  obtain ⟨hF, hmean, hcancel, hvar⟩ := hf
  obtain ⟨hc, hgap⟩ := mean_deficit hn₀ hiso hsg ht
  obtain ⟨hc', hgap'⟩ := mean_deficit hn₀ hiso hsg (show 0 < 3/2*t by positivity)
  have hi₀ : Integrable (fun v => 1 - c v) ν := (integrable_const _).sub hc
  have hi₁ : Integrable (fun v => 1 - c' v) ν := (integrable_const _).sub hc'
  have hL : Integrable (rowLoss μ a β) ν := by
    have hcm : AEMeasurable c ν := hc.aemeasurable
    refine (hi₀.const_mul 1.05).mono_nonneg (hcm.log.neg.aestronglyMeasurable) ?_ ?_
    · exact directionLaw_unit.mono fun v hv => (row_loss_bounds hiso hsg hb hb' hv).1
    · exact directionLaw_unit.mono fun v hv => (row_loss_bounds hiso hsg hb hb' hv).2
  have hgap₁ : (∫ v, 1-c v ∂ν) ≤ 0.75/8000 := by
    refine hgap.trans ?_
    calc
      _ ≤ 3 / (4 * (n:ℝ)) * 1 := by gcongr; exact pow_le_one₀ ht.le ht'
      _ ≤ _ := by rw [mul_one]; norm_num; field_simp; linarith
  have hm₀ := Nat.cast_nonneg (α := ℝ) m
  have hgap₂ : (m:ℝ) * (∫ v, 1-c v ∂ν) ≤ 0.75 := by
    refine (mul_le_mul_of_nonneg_left hgap hm₀).trans ?_
    calc
      _ ≤ (m:ℝ) * (3 / (4 * n) * k^2) := by gcongr
      _ = 0.75 := by
        rw [← hm]
        have : 0 < (m:ℝ) := by nlinarith
        field_simp
        ring
  have he : Integrable e ν := (hi₁.const_mul _).div_const _
  have he₁ : (∫ v, e v ∂ν) ≤ 24/8000 := by
    unfold e
    rw [integral_div, integral_const_mul]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap' (by positivity)) hk.le).trans ?_
    field_simp
    nlinarith only [htk, mul_le_mul_of_nonneg_left hnr hk.le, hk]
  have hY : AEMeasurable Y ν :=
    (aemeasurable_const.sub (measurable_parallel hsg hb')).div_const _
  have he₀ : ∀ᵐ v ∂ν, 0 ≤ e v ∧ Y v ≤ e v := by
    filter_upwards [directionLaw_unit] with v hv
    have h := (tilted_parallel_bounds hiso hsg ht ht' hv).2
    exact ⟨div_nonneg ((le_max_right _ _).trans h) hk.le,
      div_le_div_of_nonneg_right ((le_max_left _ _).trans h) hk.le⟩
  have hc₀ : ∀ᵐ v ∂ν, 0.9 ≤ c v ∧ c v ≤ 1 :=
    directionLaw_unit.mono fun v hv => row_factor_bounds hiso hsg hb hb' hv
  obtain ⟨hT, hlim⟩ := integral_clipped_trace hw' hc hF he hY hc₀ he₀
    hmean hcancel hvar hgap₁ he₁ hm₀
  have heq : (fun v => max (F v / c v - w + Y v) (-3)) =ᵐ[ν] clippedTrace μ a β k := by
    filter_upwards [directionLaw_unit] with v hv
    dsimp only [clippedTrace]
    rw [tilt_trace_identity hsg hb' hv t]
    unfold F c Y t
    congr 1
    field_simp
  have hT' := hT.congr heq
  rw [integral_congr_ae heq] at hlim
  have hL₁ : (∫ v, rowLoss μ a β v ∂ν) ≤ 1.05 * (∫ v, 1-c v ∂ν) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hL (hi₀.const_mul _)
      (directionLaw_unit.mono fun v hv => (row_loss_bounds hiso hsg hb hb' hv).2)
  refine ⟨hL, hT', ?_⟩
  rw [integral_add (hL.const_mul _) (hT'.const_mul _), integral_const_mul, integral_const_mul]
  change (m:ℝ) * (∫ v, 1-c v ∂ν) + (∫ v, clippedTrace μ a β k v ∂ν) ≤ 0.1625 at hlim
  linarith only [mul_le_mul_of_nonneg_left hlim hd, mul_le_mul_of_nonneg_left hL₁ hm₀,
    mul_le_mul_of_nonneg_right hgap₂ (sub_nonneg.mpr hd'), hd', hgap₂]

end TiltAverage

section RadialCancellation

open MeasureTheory ProbabilityTheory NLAlib Real

variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Fin n → ℝ} {k w d : ℝ}

private lemma cancel_scalar {β b H F : ℝ} (hk : 0 < k)
    (hβ : 0 < β) (hβ' : β < 1) (ht : β = k*w/(1+k*w)) (hw : 0 < w)
    (hb : b = β * (n + (m:ℝ)*k))
    (h : β*F + (β*n-b)*H + b ≤ (β*n-b)*(1-β)^(-(1/2:ℝ)) +
      β^2 * (1-β)^(-(3/2:ℝ)) + b) :
    m * (1 - √(1-β)*H) + √(1-β)*F / k ≤ w := by
  have hp := sub_pos.mpr hβ'
  have h₁ : √(1-β) * (1-β)^(-(1/2:ℝ)) = 1 := by
    rw [sqrt_eq_rpow, ← rpow_add hp, add_neg_cancel, rpow_zero]
  have h₂ : √(1-β) * (1-β)^(-(3/2:ℝ)) = (1-β)⁻¹ := by
    rw [sqrt_eq_rpow, ← rpow_add hp, show 1/2 + -(3/2:ℝ) = -1 by norm_num,
      rpow_neg hp.le, rpow_one]
  have h₃ : β^2 * (1-β)⁻¹ = β * (k*w) := by
    rw [ht]
    have ht' := mul_pos hk hw
    field_simp
    ring
  have h' := mul_le_mul_of_nonneg_left h (sqrt_nonneg (1-β))
  rw [mul_add _ _ b, mul_add _ _ b, mul_add _ ((β*n-b)*_), mul_left_comm _ (β*n-b),
    h₁, mul_left_comm _ (β^2), h₂, h₃, hb] at h'
  rw [← mul_div_cancel_right₀ (m * (1 - √(1-β)*H)) hk.ne', ← add_div, div_le_iff₀ hk]
  apply le_of_mul_le_mul_left _ hβ
  linarith only [h']

/-- The radial mean cancellation. The kernel acts on the squared length
of a single coordinate of the random direction. Its positivity transfers
the norm MGF bound to the signed expression in the trace estimate. -/
theorem radial_cancellation (hn : 6 ≤ n) (hk : 0 < k)
    (hm : (m:ℝ) * k^2 = n) (hw : 0 < w) (hw' : w ≤ 1)
    (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ) :
    let β := k*w/(1+k*w)
    let F := fun v => rowTraceShift μ a β v / k
    let ν := directionLaw n
    0 ≤ (∫ v, F v ∂ν) ∧ m * (∫ v, 1 - rowFactor μ a β v ∂ν) + (∫ v, F v ∂ν) ≤ w := by
  intro β F ν
  have hn₀ : 1 ≤ n := by omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn₀
  let i : Fin n := ⟨0, hn₀⟩
  let b := β * (n + (m:ℝ)*k)
  have hβ : 0 < β := by unfold β; positivity
  have hβ' : β < 1 := by unfold β; rw [div_lt_iff₀ (by positivity)]; linarith
  have hb : b ≤ n := by
    unfold b β
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hm, congrArg (fun z => z*w) hm,
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) hw']
  let Z (ω) := ‖WithLp.toLp 2 (a ω)‖^2
  let H (ω) := axisAverage i β (Z ω)
  obtain ⟨hH, hFH, hC, hF, hF₀, hZexp⟩ := radial_row_data hiso hsg hβ hβ' i
  have hI : Integrable Z μ := by
    simpa only [Matrix.one_mulVec] using
      hiso.integrable_norm_mulVec_sq (1 : Matrix (Fin n) (Fin n) ℝ)
  have hmean : (∫ ω, Z ω ∂μ) = n := by simpa only [Fintype.card_fin] using hiso.integral_norm_sq
  have hmgf (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      Integrable (fun ω => exp (β * Z ω / 2 * t)) μ ∧
      (∫ ω, exp (β * Z ω / 2 * t) ∂μ) ≤ (1 - β*t)^(-((n:ℝ)/2)) := by
    have he : 2 * (β*t/2) * ((1 : NNReal) : ℝ) = β*t := by rw [NNReal.coe_one]; ring
    have hlt := he.trans_lt ((mul_le_of_le_one_right hβ.le ht.2).trans_lt hβ')
    have hid (ω) : β * Z ω / 2 * t = β*t/2 * ‖WithLp.toLp 2 (a ω)‖^2 := by unfold Z; ring
    simp_rw [hid]
    refine ⟨hsg.integrable_exp_mul_norm_sq hlt, ?_⟩
    simpa only [he, Fintype.card_fin] using hsg.integral_exp_mul_norm_sq_le
      (div_nonneg (mul_nonneg hβ.le ht.1) (by norm_num)) hlt
  have hu := axis_comparison i hn hb hβ hβ' (Z := Z) (fun _ => sq_nonneg _) hI hmean hZexp hmgf
  have hid (ω) : (β * Z ω - b) * H ω + b =
      β * ((Z ω - n) * H ω) + (β * n - b) * H ω + b := by ring
  have he : (∫ ω, (β * Z ω - b) * H ω + b ∂μ) =
      β * (∫ ω, (Z ω - n) * H ω ∂μ) + (β * n - b) * (∫ ω, H ω ∂μ) + b := by
    simp_rw [hid]
    rw [integral_add ((hFH.const_mul β).fun_add (hH.const_mul _)) (integrable_const _),
      integral_add (hFH.const_mul _) (hH.const_mul _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have hc := (row_factor_average hsg hβ.le hβ').1
  unfold F
  rw [integral_div]
  refine ⟨div_nonneg hF₀ hk.le, ?_⟩
  rw [integral_sub (integrable_const 1) hc, integral_const, probReal_univ, one_smul, hC, hF]
  exact cancel_scalar hk hβ hβ' rfl hw (show b = _ from rfl) (he.symm.trans_le hu)

/-- Only the angular variance estimate remains as a hypothesis. -/
theorem tilt_trace_of_variance (hn : 8000 ≤ n) (hk : 0 < k) (hk' : k ≤ 1)
    (hm : (m:ℝ) * k^2 = n) (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hvar : let β := k*w/(1+k*w)
            let F := fun v => rowTraceShift μ a β v / k
            let ν := directionLaw n
            MemLp F 2 ν ∧ (∫ v, (F v - ∫ u, F u ∂ν)^2 ∂ν) ≤ 1.15) :
    let β := k*w/(1+k*w)
    let ν := directionLaw n
    Integrable (rowLoss μ a β) ν ∧ Integrable (clippedTrace μ a β k) ν ∧
      (∫ v, m * rowLoss μ a β v + d * clippedTrace μ a β k v ∂ν) ≤ 0.8 - 0.6*d := by
  obtain ⟨h₁, h₂⟩ := radial_cancellation (by omega) hk hm hw hw' hiso hsg
  exact tilt_trace_of_radial hn hk hk' hm hw hw' hd hd' hiso hsg ⟨hvar.1, h₁, h₂, hvar.2⟩

end RadialCancellation

end SubGaussian.UpperTails
