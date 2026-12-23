import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import SingularValueBounds.UnitUpper.Rotation
import SingularValueBounds.UnitUpper.SphericalMoments
import SingularValueBounds.UnitUpper.TiltedRows
import SingularValueBounds.UnitUpper.Trace
import SingularValueBounds.UnitUpper.Volumes
import SingularValueBounds.Scalar.CauchySchwarz

/-! # The tangent derivative and the integrated variance bound -/

namespace SubGaussian.UpperTails

section ClippedMoment

open Real

private lemma exp_scale (x : ℝ) : x * exp 1 ≤ exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (x-1)) (exp_pos 1).le
  rwa [sub_add_cancel, ← exp_add, sub_add_cancel] at h

private lemma exp_linear_quadratic {x : ℝ} (hx : 0 ≤ x) :
    x + x^2/2 ≤ 3 * exp (3*x/8) := by
  have hl : x ≤ exp (3*x/8) := by
    linarith only [exp_scale (3*x/8), mul_le_mul_of_nonneg_left exp_one_gt_d9.le hx, hx]
  have hq : x/2 ≤ exp (3*x/16) := by
    linarith only [exp_scale (3*x/16), mul_le_mul_of_nonneg_left exp_one_gt_d9.le hx, hx]
  have h := pow_le_pow_left₀ (by positivity) hq 2
  rw [sq (exp _), ← exp_add, show 3*x/16 + 3*x/16 = 3*x/8 by ring] at h
  linarith only [hl, h]

private lemma cubic_exp {x : ℝ} (hx : 0 ≤ x) :
    x^3 ≤ 1.35 * exp x := by
  have h : x/3 * 2.718 ≤ exp (x/3) := by
    linarith only [exp_scale (x/3), mul_le_mul_of_nonneg_left exp_one_gt_d9.le hx, hx]
  have hq := pow_le_pow_left₀ (by positivity) h 3
  rw [pow_succ (exp _), sq (exp _), ← exp_add, ← exp_add,
    show x/3 + x/3 + x/3 = x by ring] at hq
  linarith only [hq, pow_nonneg hx 3]

/-- Clip the squared row norm at n before integrating in the direction v.
This finite-difference bound avoids differentiating a sphere integral. -/
theorem clipped_exp {n t B N : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hB : 0 ≤ B) :
    let δ := N - n
    let c := n / max n N
    let β := t/(1+t)
    δ^2 * B * exp (β*B/2) ≤ δ^2 * (c * B * exp (β*(c*B)/2)) +
      4.05 * √n * (1+t) * exp (β*B/2 + 3*(B/(1+t))/8 + δ/√n) := by
  intro δ c β
  rcases le_or_gt N n with h | h
  · rw [show c = 1 by unfold c; rw [max_eq_left h, div_self hn.ne'], one_mul, ← mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hN := hn.trans h
  have hδ : 0 < δ := sub_pos.mpr h
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_one (by positivity)).mpr (le_max_left _ _)
  have hβ : 0 ≤ β := by unfold β; positivity
  let a := β*B/2
  have ha : 0 ≤ a := by unfold a; positivity
  have h₁ : B * exp a - c * B * exp (c*a) ≤ (1-c) * (B*(1+a)) * exp a := by
    have hstep := mul_le_mul_of_nonneg_right (add_one_le_exp (c*a-a)) (exp_pos a).le
    rw [← exp_add, sub_add_cancel] at hstep
    linarith only [mul_le_mul_of_nonneg_left hstep (mul_nonneg hc.le hB),
      mul_nonneg (sq_nonneg (1-c)) (mul_nonneg (mul_nonneg hB ha) (exp_pos a).le)]
  have h₂ : B*(1+a) ≤ 3 * (1+t) * exp (3*(B/(1+t))/8) := by
    have he' : a = t * (B/(1+t))/2 := by unfold a β; ring
    rw [he']
    calc
      _ = (1+t) * (B/(1+t) + t * (B/(1+t))^2/2) := by field_simp
      _ ≤ (1+t) * (B/(1+t) + (B/(1+t))^2/2) := by gcongr; exact mul_le_of_le_one_left (by positivity) ht'
      _ ≤ _ := by
        rw [mul_comm (3:ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left (exp_linear_quadratic (by positivity)) (by positivity)
  have h₃ : δ^2 * (1-c) ≤ 1.35 * √n * exp (δ / √n) := by
    have he : 1-c = δ/N := by unfold δ c; rw [max_eq_right h.le]; field_simp
    rw [he, ← mul_div_assoc, ← pow_succ]
    refine (div_le_div_of_nonneg_left (by positivity) hn h.le).trans ?_
    have heq : δ^3 / n = √n * (δ/√n)^3 := by
      field_simp
      rw [sq_sqrt hn.le]
    rw [heq, mul_comm (1.35:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (cubic_exp (by positivity)) (by positivity)
  rw [← sub_le_iff_le_add', show β*(c*B)/2 = c*a by unfold a; ring, mul_assoc, ← mul_sub]
  calc
    _ ≤ δ^2 * ((1-c)*(B*(1+a))*exp a) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
    _ = δ^2*(1-c) * (B*(1+a)) * exp a := by ring
    _ ≤ (1.35 * √n * exp (δ / √n)) * (3 * (1+t) * exp (3*(B/(1+t))/8)) * exp a := by gcongr
    _ = _ := by unfold a; rw [exp_add, exp_add]; ring

open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {n : ℕ} {c β : ℝ}

private lemma clipped_coeff (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ n) (k : ℕ) :
    (1/2 : ℝ)^k / k.factorial * y^(k+1) *
      (∏ i ∈ range (k+1), ((2*(i:ℝ)+1)/(n+2*(i:ℝ)))) ≤ Ring.multichoose (3/2 : ℝ) k := by
  induction k with
  | zero =>
    simp
    field_simp
    exact hy'
  | succ k ih =>
    have hstep : (1/2 : ℝ) / ((k:ℝ)+1) * y *
        ((2*((k:ℝ)+1)+1)/(n+2*((k:ℝ)+1))) ≤ (3/2+(k:ℝ))/(k+1) := by
      field_simp
      nlinarith only [hy', mul_le_mul_of_nonneg_right hy' (Nat.cast_nonneg (α := ℝ) k),
        Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k:ℝ)]
    rw [multichoose_succ, prod_range_succ, Nat.factorial_succ, pow_succ, pow_succ y (k+1)]
    refine le_trans ?_ (mul_le_mul ih hstep (by positivity) (multichoose_nonneg (by norm_num) _))
    push_cast
    exact le_of_eq (by field_simp)

local notation "E" => EuclideanSpace ℝ

theorem clipped_direction [Nonempty (Fin n)] (a : E (Fin n)) (hc : 0 ≤ c)
    (ha : c*‖a‖^2 ≤ n) (hβ : 0 ≤ β) (hβ' : β < 1) :
    (∫ v, c * ⟪a,v⟫^2 * exp (β * (c * ⟪a,v⟫^2) / 2) ∂directionLaw n) ≤
      (1-β)^(-(3/2 : ℝ)) := by
  let b := fun v : E (Fin n) => c * ⟪a,v⟫^2
  let f := fun k : ℕ => fun v => b v * ((β * b v / 2)^k / k.factorial)
  have hb (v) : 0 ≤ b v := by unfold b; positivity
  have hsum := (NormedSpace.expSeries_div_hasSum_exp (β * n / 2)).mul_left (n:ℝ)
  have hi : HasSum (fun k => ∫ v, f k v ∂directionLaw n)
      (∫ v, b v * exp (β * b v / 2) ∂directionLaw n) := by
    refine hasSum_integral_of_dominated_convergence
      (fun k _ => (n:ℝ) * ((β * n / 2)^k / k.factorial))
      (fun k => by unfold f b; fun_prop) ?_ (ae_of_all _ fun _ => hsum.summable)
      (integrable_const _) ?_
    · intro k
      filter_upwards [directionLaw_unit] with v hv
      have h₀ := abs_real_inner_le_norm a v
      rw [hv, mul_one] at h₀
      have h₁ : b v ≤ n :=
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h₀.trans (le_abs_self _))) hc).trans ha
      have := hb v
      rw [norm_of_nonneg (show 0 ≤ f k v by unfold f; positivity)]
      unfold f
      gcongr
    · rw [Real.exp_eq_exp_ℝ]
      exact ae_of_all _ fun v => (NormedSpace.expSeries_div_hasSum_exp (β * b v / 2)).mul_left (b v)
  refine hasSum_le (fun k => ?_) hi (negative_binomial (3/2) hβ hβ')
  have he (v : E (Fin n)) :
      f k v = ((1/2:ℝ)^k / k.factorial * c^(k+1) * β^k) * ⟪a,v⟫^(2*(k+1)) := by
    unfold f b
    rw [pow_mul, pow_succ c, pow_succ _ k, div_pow, mul_pow, mul_pow, one_div (2:ℝ), inv_pow]
    ring
  simp_rw [he]
  rw [integral_const_mul, direction_moment]
  have h := clipped_coeff (Fin.pos_iff_nonempty.mpr inferInstance) (by positivity) ha k
  convert! mul_le_mul_of_nonneg_right h (pow_nonneg hβ k) using 1
  rw [mul_pow]
  ring

end ClippedMoment

section TiltRadialExp

open MeasureTheory Real NLAlib Finset
open scoped Matrix RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → Fin n → ℝ} {t : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma rotated_subgaussian (ha : IsSubgaussianVector a 1 μ)
    (U : E (Fin n) ≃ₗᵢ[ℝ] E (Fin n)) :
    IsSubgaussianVector (fun ω => (U (WithLp.toLp 2 (a ω))).ofLp) 1 μ := by
  refine ⟨fun u => ?_⟩
  let y := U.symm (WithLp.toLp 2 u)
  have hy : U y = WithLp.toLp 2 u := U.apply_symm_apply _
  have he (ω) : u ⬝ᵥ (U (WithLp.toLp 2 (a ω))).ofLp = y.ofLp ⬝ᵥ a ω := by
    have h := U.inner_map_map (WithLp.toLp 2 (a ω)) y
    rw [hy, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, WithLp.ofLp_toLp, WithLp.ofLp_toLp] at h
    exact h
  simp_rw [he]
  simpa only [WithLp.toLp_ofLp, y, LinearIsometryEquiv.nnnorm_map] using
    ha.hasSubgaussianMGF y.ofLp

/-- A scalar multiple of the identity and a rank-one projection can be
diagonalised by one reflection. -/
lemma row_rank_one_exp (ha : IsSubgaussianVector a 1 μ) (v : E (Fin n)) (hv : ‖v‖ = 1)
    (hn : 1 ≤ n) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c+d < 1) :
    let F := fun ω => exp ((c * ‖WithLp.toLp 2 (a ω)‖^2 + d * (v.ofLp ⬝ᵥ a ω)^2) / 2)
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ (√(1-(c+d)))⁻¹ * (√(1-c))⁻¹ ^ n := by
  intro F
  let i : Fin n := ⟨0, hn⟩
  let e : E (Fin n) := EuclideanSpace.single i 1
  let U := Submodule.reflection (Submodule.span ℝ {v-e})ᗮ
  have hU : U v = e := Submodule.reflection_sub (by simp [e, hv])
  let X := fun ω => (U (WithLp.toLp 2 (a ω))).ofLp
  have hnorm (ω) : ‖WithLp.toLp 2 (X ω)‖ = ‖WithLp.toLp 2 (a ω)‖ := by simp [X]
  have hcoord (ω) : X ω i = v.ofLp ⬝ᵥ a ω := by
    have h := U.inner_map_map v (WithLp.toLp 2 (a ω))
    rw [hU, EuclideanSpace.inner_eq_star_dotProduct v, star_trivial, WithLp.ofLp_toLp, dotProduct_comm] at h
    simpa only [X, e, EuclideanSpace.inner_single_left, map_one, one_mul] using h
  let b := fun j => c + if j = i then d else 0
  have hb (j) : 0 ≤ b j := by unfold b; split_ifs <;> positivity
  have hb' (j) : 0 < 1 - 1 * b j := by unfold b; split_ifs <;> linarith
  have h := diagonal_exp (X := X) (rotated_subgaussian ha U) b hb zero_le_one hb'
  have hF (ω) : exp (1/2 * ∑ j, b j * X ω j ^ 2) = F ω := by
    unfold b F
    simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
      if_true, ← mul_sum, ← EuclideanSpace.norm_toLp_sq_eq_sum_sq, hnorm, hcoord]
    rw [one_div, inv_mul_eq_div]
  simp_rw [hF] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [one_mul]
  have hprod : (∏ j ∈ univ.erase i, (√(1 - b j))⁻¹) = (√(1-c))⁻¹ ^ (n-1) := by
    rw [prod_eq_pow_card (b := (√(1-c))⁻¹) (fun j hj => by simp [b, (mem_erase.mp hj).1]),
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [hprod, show b i = c + d by simp [b]]
  have hinv : 1 ≤ (√(1-c))⁻¹ := (one_le_inv₀ (sqrt_pos.mpr (by linarith))).mpr
    ((sqrt_le_left zero_le_one).mpr (by linarith))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv (Nat.sub_le _ _)) (by positivity)

private lemma log_upper_sq {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    -log (1-c) ≤ c + c^2/(2*(1-c)) := by
  let f := fun u => u + u^2/(2*(1-c)) + log (1-u)
  have h₀ := sub_pos.mpr hc'
  have hd (u : ℝ) (hu : u ∈ Set.Icc 0 c) :
      HasDerivAt f (1 + 2*u/(2*(1-c)) + -1/(1-u)) u := by
    have := sub_pos.mpr (hu.2.trans_lt hc')
    simpa using! ((hasDerivAt_id' u).add ((hasDerivAt_pow 2 u).div_const (2*(1-c)))).add
      (((hasDerivAt_id' u).const_sub 1).log this.ne')
  have hm : MonotoneOn f (Set.Icc 0 c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Icc]
    · exact fun _ hx => (hd _ (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have := sub_pos.mpr (hx.2.trans hc')
    rw [(hd x (Set.Ioo_subset_Icc_self hx)).deriv]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hx.2.le hx.1.le]
  have hh := hm (Set.left_mem_Icc.mpr hc) (Set.right_mem_Icc.mpr hc) hc
  unfold f at hh
  norm_num at hh
  linarith

private lemma tail_exp (hn : 8000 ≤ n) :
    exp (-(n:ℝ) / √n) * (√(1-2/√n))⁻¹ ^ n ≤ 2.8 := by
  have hn₀ : 0 < n := by omega
  have hn' : (8000:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 89 ≤ √n := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hq : 2/√n ≤ 0.023 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hr : 0 < 1-2/√n := by linarith
  have hlog : log (exp (-(n:ℝ)/√n) * (√(1-2/√n))⁻¹ ^ n) ≤ 1.024 := by
    rw [log_mul (by positivity) (by positivity), log_exp, log_pow, log_inv, log_sqrt hr.le]
    have ht := log_upper_sq (by positivity : (0 : ℝ) ≤ 2/√n) (by linarith)
    have hre : (n : ℝ)/2 * ((2/√n)^2 / (2*(1-2/√n))) ≤ 1.024 := by
      rw [div_pow, sq_sqrt (by positivity)]
      field_simp
      rw [div_le_iff₀ (by linarith : (0:ℝ) < √n - 2)]
      linarith only [hu]
    rw [show -(n:ℝ) / √n = -(n:ℝ)/2 * (2/√n) by ring]
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n), hre]
  refine (le_exp_of_log_le hlog).trans ?_
  rw [show (1.024:ℝ) = 1 + 0.024 by norm_num, exp_add]
  exact (mul_le_mul exp_one_lt_d9.le
    (exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 0.024 by norm_num) (by norm_num))
    (exp_pos _).le (by norm_num)).trans (by norm_num)

/-- The inflation of the tilt in the distinguished direction is allowed
simultaneously with the radial exponential used to absorb the third moment. -/
theorem tilted_radial_exp (hn : 8000 ≤ n) (ha : IsSubgaussianVector a 1 μ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (v : E (Fin n)) (hv : ‖v‖ = 1) :
    let β := t/(1+t)
    let G := fun ω => exp (rowLambda a β v ω + 3*((v.ofLp ⬝ᵥ a ω)^2 / (1+t))/8 +
      (‖WithLp.toLp 2 (a ω)‖^2 - n)/√n)
    Integrable G μ ∧ √(1-β) * (∫ ω, G ω ∂μ) ≤ 6.5 := by
  intro β G
  let c := 2/√n
  let d := β + 3/(4*(1+t))
  have hn₀ : 0 < n := by omega
  have hn' : (8000:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 89 ≤ √n := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hq : c ≤ 0.023 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d β; positivity
  have he : 1-(c+d) = (1-β)*(1/4-c*(1+t)) := by unfold d β; field_simp; ring
  have hb : 0 < 1-β := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have h₀ : 0.2 ≤ 1/4-c*(1+t) := by
    linarith only [hq, mul_le_of_le_one_right hc.le ht']
  have hcd : 0 < 1-(c+d) := by rw [he]; exact mul_pos hb (by linarith)
  have hfactor : √(1-β) * (√(1-(c+d)))⁻¹ ≤ 2.25 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hb.le, sq_sqrt hcd.le, he]
    linarith only [mul_le_mul_of_nonneg_left h₀ hb.le, hb]
  let F := fun ω => exp ((c * ‖WithLp.toLp 2 (a ω)‖^2 + d * (v.ofLp ⬝ᵥ a ω)^2) / 2)
  have hid : G = fun ω => exp (-(n:ℝ)/√n) * F ω := by
    ext ω
    unfold G F rowLambda d c
    rw [← exp_add]
    congr 1
    field_simp
    ring
  obtain ⟨hi, h⟩ := row_rank_one_exp ha v hv (by omega) hc.le hd (sub_pos.mp hcd)
  rw [hid, integral_const_mul]
  refine ⟨hi.const_mul _, ?_⟩
  calc
    _ ≤ √(1-β) * (exp (-(n:ℝ)/√n) * ((√(1-(c+d)))⁻¹ * (√(1-c))⁻¹ ^ n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (exp_pos _).le) (sqrt_nonneg _)
    _ = (√(1-β) * (√(1-(c+d)))⁻¹) * (exp (-(n:ℝ)/√n) * (√(1-c))⁻¹ ^ n) := by ring
    _ ≤ _ := (mul_le_mul hfactor (tail_exp hn) (by positivity) (by norm_num)).trans (by norm_num)

end TiltRadialExp

section TiltSquare

open Real NLAlib MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace ENNReal

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → Fin n → ℝ} {t : ℝ}

/-- Second moment of the centred squared norm, from the projection estimate. -/
theorem row_norm_variance (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ) :
    let N := fun ω => ‖WithLp.toLp 2 (a ω)‖^2
    Integrable (fun ω => (N ω - n)^2) μ ∧ (∫ ω, (N ω - n)^2 ∂μ) ≤ 2*n := by
  intro N
  have h₂ : MemLp N 2 μ := by
    unfold N
    simp_rw [EuclideanSpace.norm_toLp_sq_eq_sum_sq]
    refine memLp_finsetSum (f := fun i ω => a ω i ^ 2) Finset.univ fun i _ => ?_
    have h₄ : MemLp (fun ω => a ω i) 4 μ := by
      simpa only [ENNReal.coe_ofNat] using hsg.memLp_apply i 4
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
        ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]⟩
    simp_rw [sq]
    exact h₄.mul' h₄
  have hμ : (∫ ω, N ω ∂μ) = n := by simpa [N] using hiso.integral_norm_sq
  have h₄ : (∫ ω, N ω^2 ∂μ) ≤ (n:ℝ)*(n+2) := by
    simpa [N, ← pow_mul] using norm_fourth_le hsg hiso
  refine ⟨(h₂.sub (memLp_const (n:ℝ))).integrable_sq, ?_⟩
  have hvar := variance_eq_sub h₂
  simp only [hμ, Pi.pow_apply] at hvar
  rw [← hμ, ← variance_eq_integral h₂.aestronglyMeasurable.aemeasurable]
  linarith only [hμ, hvar, h₄]

private lemma iterated_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {R : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {f : X → Y → ℝ} {g : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hm : AEStronglyMeasurable (Function.uncurry f) (P.prod R))
    (hf : ∀ x y, 0 ≤ f x y) (hg : Integrable g P)
    (hi : ∀ᵐ x ∂P, Integrable (f x) R ∧ c * (∫ y, f x y ∂R) ≤ g x) :
    Integrable (Function.uncurry f) (P.prod R) ∧
      c * (∫ x, ∫ y, f x y ∂R ∂P) ≤ ∫ x, g x ∂P := by
  have h : Integrable (Function.uncurry f) (P.prod R) := by
    refine (integrable_prod_iff hm).mpr ⟨hi.mono fun _ h => h.1, ?_⟩
    refine (hg.div_const c).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [hi] with x hx
    simp only [Function.uncurry_apply_pair, norm_of_nonneg (hf _ _)]
    rw [norm_of_nonneg (integral_nonneg (hf x)), le_div_iff₀ hc, mul_comm]
    exact hx.2
  refine ⟨h, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae (h.integral_prod_left.const_mul c) hg (hi.mono fun _ h => h.2)

private noncomputable def clipped (n : ℕ) (β : ℝ) (y : Fin n → ℝ) (v : E (Fin n)) :=
  let N := ‖WithLp.toLp 2 y‖^2
  let B := (n / max (n:ℝ) N) * (v.ofLp ⬝ᵥ y)^2
  (N - n)^2 * (B * exp (β*B/2))

private lemma clipped_measurable (n : ℕ) (β : ℝ) :
    Measurable (Function.uncurry (clipped n β)) := by
  unfold Function.uncurry clipped
  simp only [EuclideanSpace.norm_toLp_sq_eq_sum_sq, dotProduct]
  fun_prop

private lemma clipped_average (hn : 1 ≤ n) (ht : 0 ≤ t) (y : Fin n → ℝ) :
    let β := t/(1+t)
    Integrable (clipped n β y) (directionLaw n) ∧
    √(1-β) * (∫ v, clipped n β y v ∂directionLaw n) ≤ (1+t)*(‖WithLp.toLp 2 y‖^2 - n)^2 := by
  intro β
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let u := WithLp.toLp 2 y
  let c : ℝ := n / max (n:ℝ) (‖u‖^2)
  have hn₀ : (0:ℝ) < n := by positivity
  have hm := hn₀.trans_le (le_max_left (n:ℝ) (‖u‖^2))
  have hc : 0 ≤ c := div_nonneg hn₀.le hm.le
  have hb : 0 ≤ β := by unfold β; positivity
  have hb' : β < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h₁ : c * ‖u‖^2 ≤ n := by
    unfold c
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hn₀.le
  have he (v : E (Fin n)) : v.ofLp ⬝ᵥ y = ⟪u,v⟫ := by
    simp [u, EuclideanSpace.inner_eq_star_dotProduct]
  constructor
  · refine Integrable.of_bound (by unfold clipped dotProduct; fun_prop)
      ((‖u‖^2 - n)^2 * (n * exp (β*n/2))) ?_
    filter_upwards [directionLaw_unit] with v hv
    have h := abs_real_inner_le_norm u v
    rw [hv, mul_one] at h
    have h₀ := (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h.trans (le_abs_self _))) hc).trans h₁
    change ‖(‖u‖^2 - n)^2 * (c * (v.ofLp ⬝ᵥ y)^2 * exp (β*(c * (v.ofLp ⬝ᵥ y)^2)/2))‖ ≤ _
    rw [he, norm_of_nonneg (by positivity)]
    gcongr
  · have h₂ : √(1-β) * (1-β)^(-(3/2:ℝ)) = 1+t := by
      have h₀ := sub_pos.mpr hb'
      rw [sqrt_eq_rpow, ← rpow_add h₀, show (1/2:ℝ) + -(3/2) = -1 by norm_num, rpow_neg_one]
      unfold β
      field_simp
      ring
    have h := mul_le_mul_of_nonneg_left (clipped_direction u hc h₁ hb hb') (sqrt_nonneg (1-β))
    rw [h₂] at h
    unfold clipped
    simp only [he, integral_const_mul]
    rw [mul_left_comm, mul_comm (1+t)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

private lemma tilted_clipped_bound (hn : 1 ≤ n) (hiso : IsIsotropic a μ)
    (hsg : IsSubgaussianVector a 1 μ) (ht : 0 ≤ t) :
    let β := t/(1+t)
    let F := fun ω => clipped n β (a ω)
    Integrable (Function.uncurry F) (μ.prod (directionLaw n)) ∧
      √(1-β) * (∫ v, ∫ ω, F ω v ∂μ ∂directionLaw n) ≤ (1+t)*(2*n) := by
  intro β F
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hb : β < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hm : AEStronglyMeasurable (Function.uncurry F) (μ.prod (directionLaw n)) :=
    ((clipped_measurable n β).comp_aemeasurable
      (hsg.aemeasurable.comp_fst.prodMk measurable_snd.aemeasurable)).aestronglyMeasurable
  obtain ⟨hint, hvar⟩ := row_norm_variance hiso hsg
  obtain ⟨hi, h⟩ := iterated_bound (f := F) (sqrt_pos.mpr (sub_pos.mpr hb)) hm
    (fun _ _ => by unfold F clipped; dsimp only; positivity) (hint.const_mul (1+t))
    (ae_of_all _ fun ω => clipped_average hn ht (a ω))
  rw [integral_const_mul, integral_integral_swap hi] at h
  exact ⟨hi, h.trans (mul_le_mul_of_nonneg_left hvar (by positivity))⟩

noncomputable def tiltSquare (a : Ω → Fin n → ℝ) (β : ℝ) (v : E (Fin n)) (ω : Ω) :=
  (‖WithLp.toLp 2 (a ω)‖^2 - n)^2 * (v.ofLp ⬝ᵥ a ω)^2 * exp (rowLambda a β v ω)

/-- The second-moment input to the spherical gradient bound. -/
theorem tilt_square_bound (hn : 8000 ≤ n) (hiso : IsIsotropic a μ)
    (hsg : IsSubgaussianVector a 1 μ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let β := t/(1+t)
    let Y := tiltSquare a β
    Integrable (Function.uncurry Y) ((directionLaw n).prod μ) ∧
      √(1-β) * (∫ v, ∫ ω, Y v ω ∂μ ∂directionLaw n) ≤ (1+t)*(2*n+26.4*√n) := by
  intro β Y
  have hn₀ : 1 ≤ n := by omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn₀
  have hb : β < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let F := fun ω => clipped n β (a ω)
  let G := fun (v : E (Fin n)) (ω : Ω) =>
    exp (rowLambda a β v ω + 3*((v.ofLp ⬝ᵥ a ω)^2 / (1+t))/8 +
      (‖WithLp.toLp 2 (a ω)‖^2 - n)/√n)
  let K := 4.05 * √n * (1+t)
  have hK : 0 ≤ K := by unfold K; positivity
  have hmG : AEStronglyMeasurable (Function.uncurry G) ((directionLaw n).prod μ) := by
    have he : Measurable (fun z : E (Fin n) × (Fin n → ℝ) =>
        exp (β*(z.1.ofLp ⬝ᵥ z.2)^2/2 + 3*((z.1.ofLp ⬝ᵥ z.2)^2 / (1+t))/8 +
          (‖WithLp.toLp 2 z.2‖^2 - n)/√n)) := by
      simp only [EuclideanSpace.norm_toLp_sq_eq_sum_sq, dotProduct]
      fun_prop
    exact (he.comp_aemeasurable
      (measurable_fst.aemeasurable.prodMk hsg.aemeasurable.comp_snd)).aestronglyMeasurable
  have hmY : AEStronglyMeasurable (Function.uncurry Y) ((directionLaw n).prod μ) := by
    have he : Measurable (fun z : E (Fin n) × (Fin n → ℝ) =>
        (‖WithLp.toLp 2 z.2‖^2 - n)^2 * (z.1.ofLp ⬝ᵥ z.2)^2 * exp (β*(z.1.ofLp ⬝ᵥ z.2)^2/2)) := by
      simp only [EuclideanSpace.norm_toLp_sq_eq_sum_sq, dotProduct]
      fun_prop
    exact (he.comp_aemeasurable
      (measurable_fst.aemeasurable.prodMk hsg.aemeasurable.comp_snd)).aestronglyMeasurable
  obtain ⟨hiG, hG⟩ := iterated_bound (f := G) (sqrt_pos.mpr (sub_pos.mpr hb)) hmG
    (fun _ _ => (exp_pos _).le) (integrable_const (6.5:ℝ))
    (directionLaw_unit.mono fun v hv => tilted_radial_exp hn hsg ht ht' v hv)
  obtain ⟨hiF, hF⟩ := tilted_clipped_bound hn₀ hiso hsg ht
  have hdom (v : E (Fin n)) (ω : Ω) : Y v ω ≤ F ω v + K * G v ω :=
    clipped_exp (by positivity : 0 < (n:ℝ)) ht ht' (sq_nonneg _)
  have hiY : Integrable (Function.uncurry Y) ((directionLaw n).prod μ) := by
    apply (hiF.swap.add (hiG.const_mul K)).mono' hmY
    filter_upwards [] with z
    rw [norm_of_nonneg (show 0 ≤ Function.uncurry Y z by
      unfold Y tiltSquare Function.uncurry; positivity)]
    exact hdom _ _
  refine ⟨hiY, ?_⟩
  have hu := integral_mono hiY (hiF.swap.add (hiG.const_mul K)) (fun z => hdom z.1 z.2)
  rw [integral_add' hiF.swap (hiG.const_mul K), integral_const_mul, integral_prod _ hiY,
    integral_prod _ hiF.swap, integral_prod _ hiG] at hu
  change (∫ v, ∫ ω, Y v ω ∂μ ∂directionLaw n) ≤
    (∫ v, ∫ ω, F ω v ∂μ ∂directionLaw n) + K * (∫ v, ∫ ω, G v ω ∂μ ∂directionLaw n) at hu
  simp only [integral_const, probReal_univ, one_smul] at hG
  refine (mul_le_mul_of_nonneg_left hu (sqrt_nonneg _)).trans ?_
  change √(1-β) * (∫ v, ∫ ω, F ω v ∂μ ∂directionLaw n) ≤ _ at hF
  unfold K
  have hc := mul_le_mul_of_nonneg_left hG hK
  unfold K at hc
  linarith only [hc, hF, mul_nonneg (sqrt_nonneg n) (show 0 ≤ 1+t by positivity)]

/-- The factor `2(n-2)` in the Poincaré inequality is sufficient at
these dimensions, even after the finite-dimensional correction. -/
theorem variance_of_tilt_square (hn : 8000 ≤ n) (hiso : IsIsotropic a μ)
    (hsg : IsSubgaussianVector a 1 μ) {k : ℝ} (hk : 0 < k) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (htk : t ≤ k)
    (hP : let β := t/(1+t)
          2 * ((n:ℝ)-2) * Var[rowTraceShift μ a β; directionLaw n] ≤
            β^2 * (1+t) * (√(1-β) * (∫ v, ∫ ω, tiltSquare a β v ω ∂μ ∂directionLaw n))) :
    Var[fun v => rowTraceShift μ a (t/(1+t)) v / k; directionLaw n] ≤ 1.15 := by
  have hn₀ : (8000:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 89 ≤ √n := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hnum : 2*n + 26.4*√n ≤ 1.15 * (2*((n:ℝ)-2)) := by
    linarith only [hr, sq_sqrt (Nat.cast_nonneg n), mul_le_mul_of_nonneg_right hr (sqrt_nonneg n)]
  have h := hP.trans (mul_le_mul_of_nonneg_left (tilt_square_bound hn hiso hsg ht ht').2
    (by positivity))
  have hv : Var[rowTraceShift μ a (t/(1+t)); directionLaw n] ≤ 1.15 * k^2 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 2*((n:ℝ)-2))
    refine h.trans ?_
    rw [show (t / (1+t))^2 * (1+t) * ((1+t)*(2*n+26.4*√n)) =
        t^2 * (2*n+26.4*√n) by field_simp]
    refine (mul_le_mul (pow_le_pow_left₀ ht htk 2) hnum (by positivity) (sq_nonneg _)).trans_eq ?_
    ring
  simp_rw [div_eq_mul_inv _ k]
  rw [variance_mul_const, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact hv

end TiltSquare

section TraceDerivative

open Real NLAlib MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Matrix RealInnerProductSpace Topology

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → Fin n → ℝ} {β : ℝ} {v : E (Fin n)}

private noncomputable def traceKernel (β : ℝ) (v y : E (Fin n)) : ℝ :=
  (‖y‖^2 - n) * exp (β/2 * ⟪y,v⟫^2)

private noncomputable def traceGradient (β : ℝ) (v y : E (Fin n)) :
    E (Fin n) →L[ℝ] ℝ :=
  (traceKernel β v y * (β * ⟪y,v⟫)) • innerSL ℝ y

private lemma kernel_deriv (β : ℝ) (v y : E (Fin n)) :
    HasFDerivAt (fun u => traceKernel β u y) (traceGradient β v y) v := by
  have h := ((innerSL ℝ y).hasFDerivAt (x := v)).pow 2
  convert! (((h.const_mul (β/2)).exp).const_mul (‖y‖^2 - n)) using 1
  ext u
  unfold traceGradient traceKernel
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private noncomputable def major (y : E (Fin n)) :=
  (‖y‖^2 + n) * (1 + ‖y‖^2) * exp (3/8 * ‖y‖^2)

private lemma major_integrable (hsg : IsSubgaussianVector a 1 μ) :
    Integrable (fun ω => major (WithLp.toLp 2 (a ω))) μ := by
  let N := fun ω => ‖WithLp.toLp 2 (a ω)‖^2
  have hi : 3/8 ∈ interior (integrableExpSet N μ) := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Iio_mem_nhds (by norm_num : (3:ℝ)/8 < 1/2)) ?_)
    intro t ht
    exact hsg.integrable_exp_mul_norm_sq (by rw [NNReal.coe_one]; linarith [mem_Iio.mp ht])
  have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hi
  apply ((h 2).add (((h 1).const_mul ((n:ℝ)+1)).add ((h 0).const_mul (n:ℝ)))).congr
  exact ae_of_all _ fun ω => by simp only [Pi.add_apply, major, N]; ring

private lemma kernel_bounds {y : E (Fin n)} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hv : ‖v‖ < 6/5) :
    ‖traceKernel β v y‖ ≤ major y ∧ ‖traceGradient β v y‖ ≤ major y := by
  have hi := (abs_real_inner_le_norm y v).trans
    (mul_le_mul_of_nonneg_left hv.le (norm_nonneg _))
  have he : β / 2 * ⟪y,v⟫^2 ≤ 3/8 * ‖y‖^2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at ht
    linarith only [ht, mul_le_mul_of_nonneg_right hβ' (sq_nonneg ⟪y,v⟫), sq_nonneg ‖y‖]
  have hk : ‖traceKernel β v y‖ ≤ (‖y‖^2+n)*exp (3/8*‖y‖^2) := by
    unfold traceKernel
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    apply mul_le_mul _ (exp_le_exp.mpr he) (exp_pos _).le (by positivity)
    refine (norm_sub_le (‖y‖^2) (n:ℝ)).trans_eq ?_
    rw [norm_of_nonneg (sq_nonneg ‖y‖), norm_of_nonneg (Nat.cast_nonneg n)]
  have hb : ‖β * ⟪y,v⟫‖ * ‖y‖ ≤ ‖y‖^2 := by
    rw [norm_mul, norm_of_nonneg hβ, Real.norm_eq_abs]
    have h := mul_le_mul hβ' hi (abs_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg y), sq_nonneg ‖y‖]
  constructor
  · exact hk.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))) (by positivity))
  · rw [traceGradient, norm_smul, innerSL_apply_norm, norm_mul, mul_assoc]
    refine (mul_le_mul hk (hb.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
      (by positivity)).trans_eq ?_
    unfold major; ring

private lemma traceGradient_measurable (hsg : IsSubgaussianVector a 1 μ) (β : ℝ) (v : E (Fin n)) :
    AEStronglyMeasurable (fun ω => traceGradient β v (WithLp.toLp 2 (a ω))) μ := by
  have h : Continuous (fun y : Fin n → ℝ => traceGradient β v (WithLp.toLp 2 y)) := by
    unfold traceGradient traceKernel; fun_prop
  exact (h.measurable.comp_aemeasurable hsg.aemeasurable).aestronglyMeasurable

private lemma trace_grad_integrable (hsg : IsSubgaussianVector a 1 μ)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hv : ‖v‖ < 6/5) :
    Integrable (fun ω => traceGradient β v (WithLp.toLp 2 (a ω))) μ :=
  (major_integrable hsg).mono' (traceGradient_measurable hsg β v)
    (ae_of_all _ fun _ => (kernel_bounds hβ hβ' hv).2)

private lemma trace_has_deriv (hsg : IsSubgaussianVector a 1 μ)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hv : ‖v‖ < 6/5) :
    HasFDerivAt (rowTraceShift μ a β)
      (√(1-β) • ∫ ω, traceGradient β v (WithLp.toLp 2 (a ω)) ∂μ) v := by
  let F := fun u (ω : Ω) => traceKernel β u (WithLp.toLp 2 (a ω))
  let D := fun u (ω : Ω) => traceGradient β u (WithLp.toLp 2 (a ω))
  have hf (u) : AEStronglyMeasurable (F u) μ := by
    have h : Continuous (fun y : Fin n → ℝ => traceKernel β u (WithLp.toLp 2 y)) := by
      unfold traceKernel; fun_prop
    exact (h.measurable.comp_aemeasurable hsg.aemeasurable).aestronglyMeasurable
  have hi : Integrable (F v) μ := (major_integrable hsg).mono' (hf v)
    (ae_of_all _ fun _ => (kernel_bounds hβ hβ' hv).1)
  have hball : ball (0 : E (Fin n)) (6/5) ∈ 𝓝 v :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv)
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := D)
    hball (Eventually.of_forall hf) hi (traceGradient_measurable hsg β v)
    (ae_of_all _ fun ω u hu => (kernel_bounds hβ hβ' (mem_ball_zero_iff.mp hu)).2)
    (major_integrable hsg) (ae_of_all _ fun ω u _ => kernel_deriv β u _)
  have heq : rowTraceShift μ a β = fun u => √(1-β) * ∫ ω, F u ω ∂μ := by
    ext u
    simp only [rowTraceShift, F, traceKernel, rowLambda, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, div_mul_eq_mul_div]
  rw [heq]
  exact hd.const_mul _

theorem rowTraceShift_contDiffAt (hsg : IsSubgaussianVector a 1 μ)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hv : ‖v‖ = 1) :
    ContDiffAt ℝ 1 (rowTraceShift μ a β) v := by
  apply contDiffAt_one_iff.mpr
  refine ⟨_, ball (0 : E (Fin n)) (6/5), isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (by rw [hv]; norm_num)), ?_,
    fun u hu => trace_has_deriv hsg hβ hβ' (mem_ball_zero_iff.mp hu)⟩
  apply continuousOn_const.fun_smul
  refine continuousOn_of_dominated (fun u _ => traceGradient_measurable hsg β u)
    (fun u hu => ae_of_all _ fun ω => (kernel_bounds hβ hβ' (mem_ball_zero_iff.mp hu)).2)
    (major_integrable hsg) (ae_of_all _ fun ω => ?_)
  unfold traceGradient traceKernel
  fun_prop

theorem rowTraceShift_fderiv (hsg : IsSubgaussianVector a 1 μ)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hv : ‖v‖ = 1) (u : E (Fin n)) :
    fderiv ℝ (rowTraceShift μ a β) v u =
      β * √(1-β) * ∫ ω, (‖WithLp.toLp 2 (a ω)‖^2 - n) * (v.ofLp ⬝ᵥ a ω) *
        (u.ofLp ⬝ᵥ a ω) * exp (rowLambda a β v ω) ∂μ := by
  have hv' : ‖v‖ < 6/5 := by rw [hv]; norm_num
  rw [(trace_has_deriv hsg hβ hβ' hv').fderiv, smul_apply,
    ContinuousLinearMap.integral_apply (trace_grad_integrable hsg hβ hβ' hv'), smul_eq_mul,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [traceGradient, traceKernel, rowLambda, smul_apply, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, smul_eq_mul,
    div_mul_eq_mul_div]
  ring

end TraceDerivative

section TraceTangent

open Real NLAlib MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → Fin n → ℝ} {β t : ℝ} {v u : E (Fin n)}

private lemma orthogonal_coords (hsg : IsSubgaussianVector a 1 μ)
    (hv : ‖v‖ = 1) (ho : ⟪v,u⟫ = 0) (hu : ‖u‖ = 1) :
    IsSubgaussianVector (fun ω (j : Bool) => (if j then v else u).ofLp ⬝ᵥ a ω) 1 μ := by
  refine ⟨fun y => ?_⟩
  let z := y true • v + y false • u
  have hz : ‖z‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
    unfold z
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hv, hu, mul_one, mul_one, sq_abs,
      sq_abs, EuclideanSpace.norm_toLp_sq_eq_sum_sq, Fintype.sum_bool]
    ring
  have he (ω : Ω) :
      y ⬝ᵥ (fun j : Bool => (if j then v else u).ofLp ⬝ᵥ a ω) = z.ofLp ⬝ᵥ a ω := by
    unfold z
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
      add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct, Fintype.sum_bool]
    rfl
  simp_rw [he]
  apply (hsg.hasSubgaussianMGF z.ofLp).mono
  rw [one_mul, one_mul, ← NNReal.coe_le_coe, NNReal.coe_pow, NNReal.coe_pow, coe_nnnorm,
    coe_nnnorm, WithLp.toLp_ofLp]
  exact hz.le

private lemma coordinate_le (x : Fin n → ℝ) (hv : ‖v‖ = 1) :
    (v.ofLp ⬝ᵥ x)^2 ≤ ‖WithLp.toLp 2 x‖^2 := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 x) v
  rw [hv, mul_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp] at h
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

private lemma square_integrable (hsg : IsSubgaussianVector a 1 μ)
    (hβ' : β ≤ 1/2) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    Integrable (tiltSquare a β v) μ ∧
      Integrable (fun ω => (u.ofLp ⬝ᵥ a ω)^2 * exp (rowLambda a β v ω)) μ := by
  let N := fun ω => ‖WithLp.toLp 2 (a ω)‖^2
  have hi : 3/8 ∈ interior (integrableExpSet N μ) := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Iio_mem_nhds (by norm_num : (3:ℝ)/8 < 1/2)) ?_)
    intro t ht
    exact hsg.integrable_exp_mul_norm_sq (by rw [NNReal.coe_one]; linarith [mem_Iio.mp ht])
  have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hi
  have he (ω) : exp (rowLambda a β v ω) ≤ exp (3/8 * N ω) := by
    rw [exp_le_exp]
    unfold rowLambda N
    linarith only [mul_le_mul_of_nonneg_right hβ' (sq_nonneg (v.ofLp ⬝ᵥ a ω)),
      coordinate_le (a ω) hv, sq_nonneg ‖WithLp.toLp 2 (a ω)‖]
  have ha := hsg.aemeasurable
  have hL : AEMeasurable (rowLambda a β v) μ := by unfold rowLambda dotProduct; fun_prop
  constructor
  · have hh : Integrable (fun ω => (N ω + n)^2 * N ω * exp (3/8 * N ω)) μ := by
      apply ((h 3).add (((h 2).const_mul (2*n:ℝ)).add ((h 1).const_mul ((n:ℝ)^2)))).congr
      exact ae_of_all _ fun ω => by simp only [Pi.add_apply]; ring
    refine hh.mono' ?_ (ae_of_all _ fun ω => ?_)
    · apply AEMeasurable.aestronglyMeasurable
      unfold tiltSquare
      simp only [EuclideanSpace.norm_toLp_sq_eq_sum_sq, dotProduct]
      fun_prop
    unfold tiltSquare
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul (mul_le_mul ?_ (coordinate_le _ hv) (sq_nonneg _) (sq_nonneg _))
      (he ω) (exp_pos _).le (by unfold N; positivity)
    apply sq_le_sq.mpr
    refine le_trans ?_ (le_abs_self _)
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg n)])
  · refine (h 1).mono' ?_ (ae_of_all _ fun ω => ?_)
    · apply AEMeasurable.aestronglyMeasurable; unfold dotProduct; fun_prop
    rw [Real.norm_of_nonneg (by positivity), pow_one]
    exact mul_le_mul (coordinate_le _ hu) (he ω) (exp_pos _).le (sq_nonneg _)

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma two_coordinates (hsg : IsSubgaussianVector a 1 μ)
    (hv : ‖v‖ = 1) (ho : ⟪v,u⟫ = 0) (hu : ‖u‖ = 1)
    (ht : 0 ≤ t) :
    let β := t/(1+t)
    let F := fun ω => exp (rowLambda a β v ω + β/2 * (u.ofLp ⬝ᵥ a ω)^2)
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ 1+t := by
  intro β F
  have h := orthogonal_coords hsg hv ho hu
  have hb : 0 ≤ β := by unfold β; positivity
  have hb' : β < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : 2 * (β/2) * ((1:NNReal) : ℝ) = β := by rw [NNReal.coe_one]; ring
  have hhi := h.integrable_exp_mul_norm_sq (he.trans_lt hb')
  have hhu := h.integral_exp_mul_norm_sq_le (by positivity) (he.trans_lt hb')
  rw [he, Fintype.card_bool, Nat.cast_ofNat, div_self (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_neg_one, show (1-β)⁻¹ = 1+t by unfold β; field_simp; ring] at hhu
  have hx (ω : Ω) :
      β/2 * ‖WithLp.toLp 2 (fun j : Bool => (if j then v else u).ofLp ⬝ᵥ a ω)‖^2 =
        rowLambda a β v ω + β/2 * (u.ofLp ⬝ᵥ a ω)^2 := by
    rw [EuclideanSpace.norm_toLp_sq_eq_sum_sq, Fintype.sum_bool]
    simp only [rowLambda, if_true, Bool.false_eq_true, if_false]
    ring
  simp_rw [hx] at hhi hhu
  exact ⟨hhi, hhu⟩

private lemma normalization_lower (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hv : ‖v‖ = 1) (ht : 0 ≤ t) :
    let β := t/(1+t)
    1 + t ≤ exp (t/2) * (∫ ω, exp (rowLambda a β v ω) ∂μ) := by
  intro β
  have hβ : β < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hi : Integrable (rowLambda a β v) μ := by
    have h := (hsg.hasSubgaussianMGF v.ofLp).memLp 2
    simp only [RCLike.re_to_real, ENNReal.coe_ofNat] at h
    exact (h.integrable_sq.const_mul β).div_const 2
  have h₁ : (∫ ω, (v.ofLp ⬝ᵥ a ω)^2 ∂μ) = 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, WithLp.toLp_ofLp, hv, one_pow]
      using hiso.integral_norm_dotProduct_sq v.ofLp
  have he := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hi (row_lambda_integrable hsg hβ hv)
  have hid : (∫ ω, rowLambda a β v ω ∂μ) = β/2 := by
    unfold rowLambda
    rw [integral_div, integral_const_mul, h₁, mul_one]
  rw [hid] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [← exp_add, ← log_le_iff_le_exp (by positivity)]
  have h := self_le_sinh_iff.mpr (log_nonneg (show (1:ℝ) ≤ 1+t by linarith))
  rw [sinh_eq, exp_neg, exp_log (by positivity)] at h
  refine h.trans_eq ?_
  unfold β; field_simp; ring

/-- A tangent at t/2 in the orthogonal direction gives the second moment
under the tilted law without dividing by its normalising integral. -/
lemma orthogonal_tilt (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hv : ‖v‖ = 1) (ho : ⟪v,u⟫ = 0) (hu : ‖u‖ = 1) :
    let β := t/(1+t)
    √(1-β) * (∫ ω, (u.ofLp ⬝ᵥ a ω)^2 * exp (rowLambda a β v ω) ∂μ) ≤ 1+t := by
  intro β
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  let F := fun ω => exp (rowLambda a β v ω)
  let G := fun ω => (u.ofLp ⬝ᵥ a ω)^2 * F ω
  have hf : Integrable F μ := row_lambda_integrable hsg (by linarith) hv
  have hg : Integrable G μ := (square_integrable hsg hb' hv hu).2
  obtain ⟨hi, h⟩ := two_coordinates hsg hv ho hu ht.le
  have hint := (hf.add ((hg.sub (hf.const_mul (1+t))).const_mul (β/2))).const_mul (exp (t/2))
  have hl := le_trans (integral_mono hint hi (fun ω => ?_)) (h.trans (normalization_lower hiso hsg hv ht.le))
  · rw [integral_const_mul, integral_add' hf ((hg.sub (hf.const_mul (1+t))).const_mul (β/2)),
      integral_const_mul, integral_sub' hg (hf.const_mul _), integral_const_mul] at hl
    have hdiff := le_of_mul_le_mul_left hl (exp_pos _)
    have hle : (∫ ω, G ω ∂μ) ≤ (1+t)*(∫ ω, F ω ∂μ) := by
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by
        change (∫ ω, F ω ∂μ) + β/2 * _ ≤ (∫ ω, F ω ∂μ) at hdiff
        linarith only [hdiff]) (by positivity : 0 < β/2))
    refine (mul_le_mul_of_nonneg_left hle (sqrt_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (row_factor_bounds hiso hsg hb.le hb' hv).2
  · have h₁ := mul_le_mul_of_nonneg_left
      (add_one_le_exp (β/2 * (u.ofLp ⬝ᵥ a ω)^2 - t/2))
      (mul_pos (exp_pos (t/2)) (show 0 < F ω from exp_pos _)).le
    rw [mul_assoc _ (F ω) (exp _)] at h₁
    change exp (t/2)*(F ω + β/2*(G ω - (1+t)*F ω)) ≤ _
    have h₀ : β * (1+t) = t := div_mul_cancel₀ _ (by positivity)
    refine le_trans (le_of_eq ?_) (h₁.trans_eq ?_)
    · unfold G
      linarith only [congrArg (fun z => z * F ω * exp (t/2)) h₀]
    · unfold F
      rw [← exp_add, ← exp_add]
      congr 1
      ring

/-- Squared directional derivative on a unit tangent vector. -/
theorem trace_tangent_bound (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (ht : 0 < t) (ht' : t ≤ 1) (hv : ‖v‖ = 1) :
    let β := t/(1+t)
    ∀ u : E (Fin n), ⟪v,u⟫ = 0 → ‖u‖ = 1 →
      (fderiv ℝ (rowTraceShift μ a β) v u)^2 ≤
        β^2 * (1+t) * (√(1-β) * ∫ ω, tiltSquare a β v ω ∂μ) := by
  intro β u ho hu
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  let F := fun ω => (‖WithLp.toLp 2 (a ω)‖^2 - n) * (v.ofLp ⬝ᵥ a ω) *
    exp (rowLambda a β v ω / 2)
  let G := fun ω => (u.ofLp ⬝ᵥ a ω) * exp (rowLambda a β v ω / 2)
  let R := fun ω => (u.ofLp ⬝ᵥ a ω)^2 * exp (rowLambda a β v ω)
  have he (ω) : exp (rowLambda a β v ω / 2) ^ 2 = exp (rowLambda a β v ω) := by
    rw [sq, ← exp_add, add_halves]
  have hf (ω) : F ω ^ 2 = tiltSquare a β v ω := by
    unfold F tiltSquare
    rw [mul_pow, mul_pow, he]
  have hg (ω) : G ω ^ 2 = R ω := by unfold G R; rw [mul_pow, he]
  have hfg (ω) : F ω * G ω = (‖WithLp.toLp 2 (a ω)‖^2 - n) * (v.ofLp ⬝ᵥ a ω) *
      (u.ofLp ⬝ᵥ a ω) * exp (rowLambda a β v ω) := by
    unfold F G
    rw [← he]
    ring
  have ha := hsg.aemeasurable
  have hf' : MemLp F 2 μ := by
    apply (memLp_two_iff_integrable_sq (f := F) ?_).mpr
    · simp_rw [hf]; exact (square_integrable hsg hb' hv hu).1
    · apply AEMeasurable.aestronglyMeasurable
      unfold F rowLambda
      simp only [EuclideanSpace.norm_toLp_sq_eq_sum_sq, dotProduct]
      fun_prop
  have hg' : MemLp G 2 μ := by
    apply (memLp_two_iff_integrable_sq (f := G) ?_).mpr
    · simp_rw [hg]; exact (square_integrable hsg hb' hv hu).2
    · apply AEMeasurable.aestronglyMeasurable
      unfold G rowLambda dotProduct
      fun_prop
  have hcs := SingularValueBounds.integral_mul_sq_le hf' hg'
  simp_rw [hf, hg, hfg] at hcs
  rw [rowTraceShift_fderiv hsg hb.le hb' hv, mul_pow]
  refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans ?_
  have h₀ : 0 ≤ ∫ ω, tiltSquare a β v ω ∂μ := integral_nonneg (by intro; unfold tiltSquare; positivity)
  have h₁ : √(1-β) * (∫ ω, R ω ∂μ) ≤ 1+t := orthogonal_tilt hiso hsg ht ht' hv ho hu
  linarith only [mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ β^2 * √(1-β) * (∫ ω, tiltSquare a β v ω ∂μ) by positivity)]

/-- Measurability in the direction only needs almost-everywhere
measurability of the original row. -/
theorem tilt_square_measurable (hsg : IsSubgaussianVector a 1 μ) (β : ℝ) :
    Measurable (fun v : E (Fin n) => ∫ ω, tiltSquare a β v ω ∂μ) := by
  let f := fun (v : E (Fin n)) (y : Fin n → ℝ) => tiltSquare id β v y
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f tiltSquare rowLambda
    simp only [id_eq, EuclideanSpace.norm_toLp_sq_eq_sum_sq, dotProduct]
    fun_prop
  have he (v) : (∫ ω, tiltSquare a β v ω ∂μ) = ∫ y, f v y ∂μ.map a := by
    have hfv : Measurable (f v) := by
      unfold f tiltSquare rowLambda
      simp only [id_eq, EuclideanSpace.norm_toLp_sq_eq_sum_sq, dotProduct]
      fun_prop
    rw [integral_map hsg.aemeasurable hfv.aestronglyMeasurable]
    rfl
  simp_rw [he]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

end TraceTangent

section DirectionVariance

open MeasureTheory ProbabilityTheory Metric NLAlib Real
open NormedSpace (normalize)
open scoped Matrix RealInnerProductSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Even functions on the sphere. Rotating an independent Gaussian pair
gives a factor 2, and normalising its length costs the inverse chi-square
moment 1/(n−2). This slightly weaker form suffices for the trace estimate. -/
theorem direction_variance (hn : 2 < n) {F H : E → ℝ}
    (hF : ∀ v, ‖v‖ = 1 → ContDiffAt ℝ 1 F v) (he : ∀ v, F (-v) = F v)
    (hH : Integrable H (directionLaw n)) (hm : Measurable H)
    (hpos : ∀ᵐ v ∂directionLaw n, 0 ≤ H v)
    (hbound : ∀ᵐ v ∂directionLaw n, ∀ u : E, ⟪v,u⟫ = 0 → ‖u‖ = 1 →
      (fderiv ℝ F v u)^2 ≤ H v) :
    MemLp F 2 (directionLaw n) ∧
    2 * ((n:ℝ)-2) * Var[F; directionLaw n] ≤ ∫ v, H v ∂directionLaw n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let ν := directionLaw n
  let γ := stdGaussian E
  let f : E → ℝ := fun x => F (normalize x)
  have hf : ∀ x ≠ 0, ContDiffAt ℝ 1 f x := fun x hx => normalized_contDiffAt hF hx
  have hfm : Measurable f := measurable_of_continuousOn_compl_singleton 0
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (sphere 0 1) := fun v hv =>
    (hF v (mem_sphere_zero_iff_norm.mp hv)).continuousAt.continuousWithinAt
  have heq : F =ᵐ[ν] f := by
    filter_upwards [directionLaw_unit] with v hv
    exact congrArg F (NormedSpace.normalize_eq_self_of_norm_eq_one hv).symm
  have hFm : AEMeasurable F ν := hfm.aemeasurable.congr heq.symm
  obtain ⟨C, hC⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn hFc
  have hi : MemLp F 2 ν := MemLp.of_bound hFm.aestronglyMeasurable C
    (directionLaw_unit.mono fun v hv => hC v (mem_sphere_zero_iff_norm.mpr hv))
  have hN := measurePreserving_normalize hn
  have hf₂ : MemLp f 2 γ := hi.comp_measurePreserving hN
  have hvar : Var[f; γ] = Var[F; ν] := by
    have h := variance_map (μ := γ) (X := F) (by rw [hN.map_eq]; exact hFm) hN.measurable.aemeasurable
    rw [hN.map_eq] at h
    exact h.symm
  have he' (x : E) : f (-x) = f x := by simp [f, he]
  obtain ⟨hfi, hineq⟩ := direction_gradient hn hF hH hm hpos hbound
  have hz := even_gaussian hn.le hf₂ hfm he' hf hfi
  rw [← variance_eq_integral hf₂.aemeasurable, hvar] at hz
  refine ⟨hi, ?_⟩
  have hp : 0 < (n:ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn)
  linarith only [(le_div_iff₀ hp).mp (hz.trans hineq)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → Fin n → ℝ} {k t : ℝ}

theorem trace_variance (hn : 8000 ≤ n) (hiso : IsIsotropic a μ)
    (hsg : IsSubgaussianVector a 1 μ) (hk : 0 < k) (ht : 0 < t) (ht' : t ≤ 1) (htk : t ≤ k) :
    let β := t/(1+t)
    let F := fun v => rowTraceShift μ a β v / k
    let ν := directionLaw n
    MemLp F 2 ν ∧ (∫ v, (F v - ∫ u, F u ∂ν)^2 ∂ν) ≤ 1.15 := by
  intro β F ν
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hβ : 0 < β := by unfold β; positivity
  have hβ' : β ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  let G := fun v => β^2*(1+t)*(√(1-β) * ∫ ω, tiltSquare a β v ω ∂μ)
  have hG : Integrable G ν :=
    ((tilt_square_bound hn hiso hsg ht.le ht').1.integral_prod_left.const_mul _).const_mul _
  have hgm : Measurable G := measurable_const.mul (measurable_const.mul (tilt_square_measurable hsg β))
  have hpos : ∀ᵐ v ∂ν, 0 ≤ G v := by
    refine ae_of_all _ fun v => ?_
    have hI : 0 ≤ ∫ ω, tiltSquare a β v ω ∂μ := by
      apply integral_nonneg
      intro ω
      unfold tiltSquare
      positivity
    unfold G
    positivity
  have he (v : E) : rowTraceShift μ a β (-v) = rowTraceShift μ a β v := by
    simp [rowTraceShift, rowLambda, WithLp.ofLp_neg]
  have hbound : ∀ᵐ v ∂ν, ∀ u : E, ⟪v,u⟫ = 0 → ‖u‖ = 1 →
      (fderiv ℝ (rowTraceShift μ a β) v u)^2 ≤ G v :=
    directionLaw_unit.mono fun v hv => trace_tangent_bound hiso hsg ht ht' hv
  obtain ⟨hi,hP⟩ := direction_variance (by omega : 2 < n)
    (fun _ hv => rowTraceShift_contDiffAt hsg hβ.le hβ' hv) he hG hgm hpos hbound
  have hf : MemLp F 2 ν := by unfold F; simp only [div_eq_mul_inv]; exact hi.mul_const _
  rw [← variance_eq_integral hf.aemeasurable]
  refine ⟨hf, variance_of_tilt_square hn hiso hsg hk ht.le ht' htk ?_⟩
  unfold G at hP
  simp only [integral_const_mul] at hP
  exact hP

/-- Averaged trace estimate for one tilted row, including truncation. -/
theorem tilt_trace {m : ℕ} {w d : ℝ} (hn : 8000 ≤ n) (hk : 0 < k) (hk' : k ≤ 1)
    (hm : (m:ℝ) * k^2 = n) (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ) :
    let β := k*w/(1+k*w)
    let ν := directionLaw n
    Integrable (rowLoss μ a β) ν ∧ Integrable (clippedTrace μ a β k) ν ∧
      (∫ v, m * rowLoss μ a β v + d * clippedTrace μ a β k v ∂ν) ≤ 0.8 - 0.6*d := by
  have htk := mul_le_of_le_one_right hk.le hw'
  exact tilt_trace_of_variance hn hk hk' hm hw hw' hd hd' hiso hsg
    (trace_variance hn hiso hsg hk (mul_pos hk hw) (htk.trans hk') htk)

end DirectionVariance

end SubGaussian.UpperTails
