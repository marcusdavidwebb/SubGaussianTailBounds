import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import SingularValueBounds.UnitUpper.Density
import SingularValueBounds.UnitUpper.Laguerre
import SingularValueBounds.UnitUpper.Normalisation
import SingularValueBounds.UnitUpper.Stopping
import SingularValueBounds.UnitUpper.Variation

/-! # The spherical tail estimate and its range -/

namespace SubGaussian.UpperTails

section SphericalProbability

open MeasureTheory Real

/-- The tangent bound for the reciprocal square at the conditional mean
bound U/p, with denominators cleared. -/
private lemma reciprocal_tangent {p U K M W : ℝ} (hp : 0 < p) (hU : 0 < U)
    (hM : 0 ≤ M) (h : 1 ≤ K * M^2 * W) :
    3 * U * p^2 ≤ K * U^3 * W + 2 * p^3 * M := by
  have h₀ : M ≠ 0 := by rintro rfl; norm_num at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero h₀)
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hU.le 3),
    mul_nonneg (sq_nonneg (U - p*M)) (show 0 ≤ U + 2*p*M by positivity)]

/-- Integrate the pointwise bound on the spherical average M and the
weighted positive variation W over the upper-tail event E. -/
theorem spherical_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} {M W : Ω → ℝ} {K R U s : ℝ}
    (hm : IntegrableOn M E μ) (hw : IntegrableOn W E μ)
    (hm0 : ∀ᵐ ω ∂μ.restrict E, 0 ≤ M ω) (hw0 : ∀ᵐ ω ∂μ.restrict E, 0 ≤ W ω)
    (hK : 0 < K) (hM : (∫ ω in E, M ω ∂μ) ≤ U)
    (hW : (∫ ω in E, W ω ∂μ) ≤ √(μ.real E) * R)
    (hpoint : ∀ᵐ ω ∂μ.restrict E, 1 ≤ K * M ω ^ 2 * W ω)
    (hp : exp (-(s^2)/2) < μ.real E) :
    (μ.real E)^2 ≤ K * R * exp (s^2/4) * U^2 := by
  let p := μ.real E
  have hp₀ : 0 < p := (exp_pos _).trans hp
  have hU : 0 < U := by
    refine lt_of_lt_of_le ((integral_pos_iff_support_of_nonneg_ae hm0 hm).mpr ?_) hM
    have hfull : Function.support M =ᵐ[μ.restrict E] Set.univ := by
      filter_upwards [hpoint] with ω hω
      have hmω : M ω ≠ 0 := by intro he; norm_num [he] at hω
      exact propext ⟨fun _ => Set.mem_univ ω, fun _ => hmω⟩
    rw [measure_congr hfull, Measure.restrict_apply_univ, pos_iff_ne_zero]
    exact (measureReal_ne_zero_iff (measure_ne_top μ E)).mp hp₀.ne'
  have ht : (∫ _ω in E, 3 * U * p^2 ∂μ) ≤
      ∫ ω in E, K * U^3 * W ω + 2 * p^3 * M ω ∂μ := by
    refine integral_mono_ae (integrable_const _)
      ((hw.const_mul _).add (hm.const_mul _)) ?_
    filter_upwards [hm0, hpoint] with ω hmω hpω
    exact reciprocal_tangent hp₀ hU hmω hpω
  rw [setIntegral_const, smul_eq_mul, integral_add (hw.const_mul _) (hm.const_mul _),
    integral_const_mul, integral_const_mul] at ht
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_right
    ((integral_nonneg_of_ae hw0).trans hW) (sqrt_pos.mpr hp₀)
  have hmain : p^2 * √p ≤ K * R * U^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos (sqrt_pos.mpr hp₀) hU)
    unfold p at *
    linarith only [ht, mul_le_mul_of_nonneg_left hW (show 0 ≤ K * U^3 by positivity),
      mul_le_mul_of_nonneg_left hM (show 0 ≤ 2 * (μ.real E)^3 by positivity),
      congrArg (fun a => a * U * (μ.real E)^2) (sq_sqrt hp₀.le)]
  have he : 1 / √p ≤ exp (s^2/4) := by
    rw [div_le_iff₀ (sqrt_pos.mpr hp₀), mul_comm]
    have h := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hp.le) (exp_pos (s^2/4)).le
    rw [← exp_half, ← exp_add, show -(s^2)/2/2 + s^2/4 = 0 by ring, exp_zero] at h
    exact h
  calc
    _ ≤ K * R * U^2 / √p := (le_div_iff₀ (sqrt_pos.mpr hp₀)).mpr hmain
    _ = K * R * U^2 * (1 / √p) := by ring
    _ ≤ K * R * U^2 * exp (s^2/4) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end SphericalProbability

section SphericalScalar

open Real Polynomial

variable {m n : ℕ} {s p : ℝ}

lemma threshold_identity (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let r := edgeRatio m n s
    (√m + √n + s) ^ 2 = m + n + √m * √n * r + √m * √n / r := by
  intro r
  have hr : 0 < r := (edgeRatio_spec hn hnm hs).1
  have ht := edgeRatio_threshold hn hnm hs
  field_simp
  linarith only [ht, congrArg (fun z => z * r) (sq_sqrt (Nat.cast_nonneg m)),
    congrArg (fun z => z * r) (sq_sqrt (Nat.cast_nonneg n))]

private lemma gap_positive (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let r := edgeRatio m n s
    0 < √m * √n * (1 / r - r) := by
  have hm := hn.trans hnm
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  exact mul_pos (by positivity) (sub_pos.mpr (hr'.trans
    ((one_lt_div hr).mpr hr')))

private lemma gap_square (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let r := edgeRatio m n s
    let x := (√m + √n + s) ^ 2
    let D := √m * √n * (1 / r - r)
    D ^ 2 = s * (2 * (√m + √n) + s) * (x - (√m - √n) ^ 2) := by
  intro r x D
  have hr : 0 < r := (edgeRatio_spec hn hnm hs).1
  have h₁ : s * (2 * (√m + √n) + s) = x - (√m + √n)^2 := by unfold x; ring
  rw [h₁, show x = _ from threshold_identity hn hnm hs]
  unfold D
  rw [add_sq (√m), sub_sq (√m), sq_sqrt (Nat.cast_nonneg m), sq_sqrt (Nat.cast_nonneg n)]
  change (√m * √n * (1 / r - r)) ^ 2 = _
  unfold r at *
  field_simp
  ring

/-- The stationary point β₊ and the decay rate w in the derivative estimate. -/
theorem spherical_parameters (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let x := (√m + √n + s) ^ 2
    let r := edgeRatio m n s
    let D := √m * √n * (1 / r - r)
    let β := (n + √m * √n / r) / x
    let w := D / x
    0 < β ∧ β < 1 ∧ 0 < w ∧
      ∀ y : ℝ, x ≤ y → (evolve m (X ^ n)).derivative.eval y / (evolve m (X ^ n)).eval y ≤
        β - w := by
  intro x r D β w
  have hm := hn.trans hnm
  have hr : 0 < r := (edgeRatio_spec hn hnm hs).1
  have hx : 0 < x := by unfold x; positivity
  have hD : 0 < D := gap_positive hn hnm hs
  refine ⟨by unfold β; positivity, (div_lt_one hx).mpr ?_, div_pos hD hx, ?_⟩
  · have h : x = (m : ℝ) + n + √m * √n * r + √m * √n / r := threshold_identity hn hnm hs
    linarith only [h, show 0 < (m : ℝ) + √m * √n * r by positivity]
  intro y hy
  have hxy : (√m + √n)^2 < y := lt_of_lt_of_le
    (pow_lt_pow_left₀ (lt_add_of_pos_right _ hs) (by positivity) (by decide)) hy
  have hp := evolve_X_pow_pos hn hnm le_rfl hxy
  have ht : (√m + √n * r) * (√m * r + √n) ≤ y * r :=
    (edgeRatio_threshold hn hnm hs).trans_le (mul_le_mul_of_nonneg_right hy hr.le)
  have hu : β - w = (n + √m * √n * r) / x := by
    unfold β w D
    ring
  rw [hu]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hx hy)
  rw [div_le_div_iff₀ hp (hx.trans_le hy), mul_comm _ y]
  exact laguerre_slope hn hnm le_rfl hr ht

/-- Re-express the two stationary values using the reciprocal root r. -/
lemma stationary_values (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let x := (√m + √n + s) ^ 2
    let r := edgeRatio m n s
    let β := (n + √m * √n / r) / x
    let α := (n + √m * √n * r) / x
    2 * rate m n s = (x * β - n * log β + m * log (1 - β)) -
      (x * α - n * log α + m * log (1 - α)) := by
  intro x r β α
  let D := √m * √n * (1 / r - r)
  have hd : 0 < D := gap_positive hn hnm hs
  have hx : x = (m : ℝ) + n + √m * √n * r + √m * √n / r := threshold_identity hn hnm hs
  have hg : √(s * (2 * (√m + √n) + s) * (x - (√m - √n)^2)) = D := by
    have h : D^2 = _ := gap_square hn hnm hs
    rw [← h, sqrt_sq hd.le]
  let t := fun ε : ℝ => (x + (√n)^2 - (√m)^2 +
    ε * √(s * (2 * (√m + √n) + s) * (x - (√m - √n)^2))) / (2 * x)
  let F := fun y : ℝ => x * y - (√n)^2 * log y + (√m)^2 * log (1-y)
  change 2 * ((F (t 1) - F (t (-1))) / 2) = _
  have ht : t 1 = β ∧ t (-1) = α := by
    have hD : D = √m * √n / r - √m * √n * r := by unfold D; ring
    have hx₀ : 0 < x := by unfold x; positivity
    unfold t β α
    rw [hg, sq_sqrt (Nat.cast_nonneg n), sq_sqrt (Nat.cast_nonneg m)]
    constructor <;> rw [div_mul_eq_div_div, div_left_inj' hx₀.ne'] <;> linarith only [hx, hD]
  rw [ht.1, ht.2]
  unfold F
  rw [sq_sqrt (Nat.cast_nonneg n), sq_sqrt (Nat.cast_nonneg m)]
  ring

/-- The scalar denominator in the derivative estimate absorbs the factor r. -/
private lemma scale_product (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let x := (√m + √n + s) ^ 2
    let r := edgeRatio m n s
    let D := √m * √n * (1 / r - r)
    let w := D / x
    16 * s ^ 2 * r * (1+r)^2 ≤ w * D * (1 - r ^ 2) ^ 2 := by
  intro x r D w
  let a := √m + √n
  let c := √m * √n
  let d := √m - √n
  have hm := hn.trans hnm
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨hr, hr', he⟩ := edgeRatio_spec hn hnm hs
  have hh : a ^ 2 - d ^ 2 = 4 * c := by unfold a d c; ring
  have hx' : a ^ 2 ≤ x := pow_le_pow_left₀ ha.le (le_add_of_nonneg_right hs.le) 2
  have h₁ : 4 * c * x ≤ (x - d ^ 2) * a ^ 2 := by
    rw [← hh]
    linarith only [mul_nonneg (sub_nonneg.mpr hx') (sq_nonneg d)]
  have h₂ : 8 * c * s * x ≤ a * D ^ 2 := by
    have hg : D ^ 2 = s * (2 * a + s) * (x - d ^ 2) := gap_square hn hnm hs
    apply le_of_mul_le_mul_left _ ha
    rw [hg]
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos ha hs).le,
      mul_nonneg (sq_nonneg s) ((mul_nonneg (by positivity : 0 ≤ 4 * c) hx.le).trans h₁)]
  have h₃ : 2 * s * a * r * (1+r)^2 ≤ c * (1 - r ^ 2) ^ 2 := by
    change c * (1 - r)^2 = s * (2 * a + s) * r at he
    have h : 2 * s * a * r ≤ c * (1-r)^2 := by
      linarith only [he, mul_nonneg (sq_nonneg s) hr.le]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (1+r))]
  unfold w
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hx]
  apply le_of_mul_le_mul_left _ (mul_pos ha hc)
  linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 8 * c * s * x by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ c * (1 - r^2)^2 by positivity)]

/-- Combine the gamma and polynomial normalisations after taking logarithms. -/
private lemma probability_log {x r D β α w b Q I c : ℝ} (n m : ℕ) (hc : 0 < c)
    (hn : 1 ≤ n) (hs : 0 < s) (hr : 0 < r) (hD : 0 < D)
    (hβ : 0 < β) (hβ' : β < 1) (hw : 0 < w) (hb : 0 < b) (hQ : 0 < Q)
    (hp : exp (-(s^2)/2) < p)
    (hscale : 16 * s ^ 2 * r * (1+r)^2 ≤ w * D * b ^ 2)
    (hI : 2 * I = (x * β - n * log β + m * log (1 - β)) -
      (x * α - n * log α + m * log (1 - α)))
    (hq : log Q ≤ n * log (n / exp 1) + (x * α - n * log α + m * log (1 - α)) -
      1 / 2 * log b)
    (h : p ^ 2 ≤ (4 * r * exp (s ^ 2 / 4) / (w * D * b ^ 2)) * (2 * π * exp 1) *
        (√(β / 2)) ^ (2 * n) / (Gamma ((n : ℝ) / 2)) ^ 2 *
        (1 - β) ^ (-(m : ℝ)) * exp (-β * x) * Q * c) :
    I - 5 * s ^ 2 / 8 < 1 / 2 * log (exp 1 * n * c / (8 * s ^ 2 * √b * (1+r)^2)) := by
  have hβ₀ := sub_pos.mpr hβ'
  have hp₀ := (exp_pos _).trans hp
  have hg₀ := Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2)
  have h₁ := log_lt_log (exp_pos _) hp
  have h₂ := log_le_log (by positivity) hscale
  have h₃ := log_le_log (by positivity) (gamma_lower (n / 2) (by positivity))
  have h₄ := log_le_log (by positivity) h
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_sqrt, log_rpow, log_exp]
    at h₁ h₂ h₃ h₄ hq ⊢
  have h₅ : log 4 = 2 * log 2 := log_four_eq
  have h₆ : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have h₇ : log 16 = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    norm_num
  push_cast at h₂ h₄
  linarith only [h₁, h₂, h₃, h₄, hq, hI, h₅, h₆, h₇]

/-- The necessary logarithmic test (large:test) at any positive displacement.
Here c is the product of the two numerical improvements. -/
theorem spherical_log_test (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) {c : ℝ} (hc : 0 < c)
    (hp : exp (-(s ^ 2) / 2) < p)
    (h : let x := (√m + √n + s) ^ 2
         let r := edgeRatio m n s
         let D := √m * √n * (1 / r - r)
         let β := (n + √m * √n / r) / x
         let w := D / x
         let Q := (evolve m (X ^ n)).eval x
         p ^ 2 ≤ (4 * r * exp (s ^ 2 / 4) / (w * D * (1 - r ^ 2) ^ 2)) * (2 * π * exp 1) *
           (√(β / 2)) ^ (2 * n) / (Gamma ((n : ℝ) / 2)) ^ 2 *
           (1 - β) ^ (-(m : ℝ)) * exp (-β * x) * Q * c) :
    let r := edgeRatio m n s
    rate m n s - 5 * s ^ 2 / 8 <
      1 / 2 * log (exp 1 * n * c / (8 * s ^ 2 * √(1 - r ^ 2) * (1 + r) ^ 2)) := by
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  obtain ⟨hβ, hβ', hw, _⟩ := spherical_parameters hn hnm hs
  have hb := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide : 2 ≠ 0))
  have hx : (√m + √n)^2 < (√m + √n + s)^2 :=
    pow_lt_pow_left₀ (lt_add_of_pos_right _ hs) (by positivity) (by decide)
  exact probability_log n m hc hn hs hr
    (gap_positive hn hnm hs) hβ hβ' hw hb (evolve_X_pow_pos hn hnm le_rfl hx) hp
    (scale_product hn hnm hs) (stationary_values hn hnm hs) (normalisation hn hnm hs) h

/-- The spherical estimate precludes a violation throughout the middle range. -/
theorem spherical_scalar (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 1 ≤ s) (hsm : s ≤ 2 * √m)
    (hp : exp (-(s ^ 2) / 2) < p)
    (h : let x := (√m + √n + s) ^ 2
         let r := edgeRatio m n s
         let D := √m * √n * (1 / r - r)
         let β := (n + √m * √n / r) / x
         let w := D / x
         let Q := (evolve m (X ^ n)).eval x
         p ^ 2 ≤ (4 * r * exp (s ^ 2 / 4) / (w * D * (1 - r ^ 2) ^ 2)) * (2 * π * exp 1) *
           (√(β / 2)) ^ (2 * n) / (Gamma ((n : ℝ) / 2)) ^ 2 *
           (1 - β) ^ (-(m : ℝ)) * exp (-β * x) * Q) : False := by
  have hs₀ := zero_lt_one.trans_le hs
  have htest := spherical_log_test hn hnm hs₀ (by norm_num : (0 : ℝ) < 1) hp (by simpa only [mul_one] using h)
  apply middle_impossible hn hnm hs hsm
  refine lt_of_lt_of_le htest ?_
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs₀
  have hb := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide : 2 ≠ 0))
  rw [mul_one (exp 1 * n)]
  refine mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right hr.le)))

end SphericalScalar

section MiddleTail

open MeasureTheory ProbabilityTheory NLAlib Real Polynomial
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s : ℝ}

def exceeds (A : Ω → Matrix (Fin m) (Fin n) ℝ) (s : ℝ) : Set Ω :=
  {ω | singularValues (A ω) 0 ≥ √m + √n + s}

omit [IsProbabilityMeasure μ] in
lemma nullMeasurable_exceeds (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ) :
    NullMeasurableSet (exceeds A s) μ := by
  have hA : AEMeasurable A μ := aemeasurable_pi_lambda _ fun i => (hsg i).aemeasurable
  simp only [exceeds, ge_iff_le, singularValues_zero_eq_specNorm]
  exact nullMeasurableSet_le aemeasurable_const
    (continuous_specNorm.measurable.comp_aemeasurable hA)

variable (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)

include hn hnm hi hiso hsg

/-- Combine the spherical bound on each matrix with the two expectations.
The factor c allows the sharper variation estimate for small s. -/
theorem spherical_test (hs : 0 < s)
    (hp : exp (-(s^2)/2) < μ.real (exceeds A s)) {c : ℝ}
    (hvar : let x := (√m+√n+s)^2
            let r := edgeRatio m n s
            let D := √m * √n * (1/r-r)
            let w := D/x
            (∫ ω in exceeds A s, variation (A ω) x w ∂μ) ≤
              √(μ.real (exceeds A s)) * (4*r / (w*D*(1-r^2)^2) * c)) :
    let x := (√m+√n+s)^2
    let r := edgeRatio m n s
    let D := √m * √n * (1/r-r)
    let β := (n + √m * √n / r) / x
    let w := D/x
    let Q := (evolve m (X^n)).eval x
    (μ.real (exceeds A s))^2 ≤
      (4*r * exp (s^2/4) / (w*D*(1-r^2)^2)) * (2*π*exp 1) * (√(β/2))^(2*n) /
        (Gamma ((n:ℝ)/2))^2 * (1-β)^(-(m:ℝ)) * exp (-β*x) * Q * c := by
  intro x r D β w Q
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let E := exceeds A s
  let M := fun ω => spherical (directionLaw n) β (A ω)
  let W := fun ω => variation (A ω) x w
  let K := (2*π*exp 1) * (√(β/2))^(2*n) / (Gamma ((n:ℝ)/2))^2 * Q * exp (-β*x)
  obtain ⟨hβ, hβ', hw, hlog⟩ := spherical_parameters hn hnm hs
  change 0 < β at hβ
  change β < 1 at hβ'
  change 0 < w at hw
  have hx : (√m + √n)^2 < x := pow_lt_pow_left₀ (lt_add_of_pos_right _ hs) (by positivity) (by decide)
  have hQ : 0 < Q := evolve_X_pow_pos hn hnm le_rfl hx
  have hg := Gamma_pos_of_pos (show 0 < (n:ℝ) / 2 by positivity)
  have hK : 0 < K := by unfold K; positivity
  have hM₀ : ∀ ω, 0 ≤ M ω := fun _ => integral_nonneg (fun _ => (exp_pos _).le)
  have hW₀ : ∀ ω, 0 ≤ W ω :=
    fun _ => integral_nonneg (fun _ => mul_nonneg (exp_pos _).le (le_max_right _ _))
  have hm := integral_spherical_le hi hsg (directionLaw_unit (n := n)) hβ.le hβ'
  have hM := (setIntegral_le_integral (s := E) hm.1 (ae_of_all _ hM₀)).trans hm.2
  have hW : IntegrableOn W E μ := (expected_variation hn hnm hi hiso hsg hs hw E).1
  have hpoint : ∀ᵐ ω ∂μ.restrict E, 1 ≤ K * M ω ^ 2 * W ω := by
    filter_upwards [ae_restrict_mem₀ (nullMeasurable_exceeds (s := s) hsg)] with ω hω
    obtain ⟨z, hz, hlow⟩ := spherical_lower (A ω) hβ
    have hu := variation_bound hn hnm (A ω) hs hw hβ hω hz hlog
    refine hlow.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
    unfold K M W Q x
    ring
  have hbound := spherical_probability hm.1.integrableOn hW (ae_of_all _ hM₀)
    (ae_of_all _ hW₀) hK hM hvar hpoint hp
  refine hbound.trans_eq ?_
  have hu : ((1-β)^(-(m:ℝ)/2))^2 = (1-β)^(-(m:ℝ)) := by
    rw [← rpow_mul_natCast (sub_nonneg.mpr hβ'.le)]
    norm_num
  rw [hu]
  unfold K
  ring

/-- The entire interval from one to the start of the net argument. -/
theorem upper_middle (hs : 1 ≤ s) (hsm : s ≤ 2 * √m) :
    (μ {ω | singularValues (A ω) 0 ≥ √m + √n + s}).toReal ≤ exp (-(s^2)/2) := by
  change μ.real (exceeds A s) ≤ _
  by_contra! hp
  have hs₀ := zero_lt_one.trans_le hs
  have hw := (spherical_parameters hn hnm hs₀).2.2.1
  have h := spherical_test hn hnm hi hiso hsg hs₀ hp (c := 1) (by
    simpa only [mul_one] using (expected_variation hn hnm hi hiso hsg hs₀ hw (exceeds A s)).2)
  exact spherical_scalar hn hnm hs hsm hp (by simpa only [mul_one] using h)

end MiddleTail

section DisplacementRate

open Real Polynomial

variable {m n : ℕ} {s r J p : ℝ}

private lemma displacement_prefactor {a b : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hn : 1 ≤ n) (hna : (n : ℝ) ≤ 4 * a ^ 2) (hb : 0 < b)
    (hscale : 3 * s ≤ a * b ^ 2) (hr : 0.61 < r) :
    let u := 4 * √2 / 3 * √a * (s * √s)
    1 / 2 * log (exp 1 * n * (2/3) / (8 * s ^ 2 * √b * (1 + r) ^ 2)) ≤
      9 / 4 * log (u / s ^ 2) - 2 := by
  have hr' : 0 < r := by linarith
  have h₁ := log_le_log (by positivity) hna
  have h₂ := log_le_log (by positivity) hscale
  have h₃ := log_le_log (by norm_num) (show 5/2 ≤ (1 + r) ^ 2 by nlinarith)
  have h₄ : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  dsimp only
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_sqrt, log_exp, log_four_eq]
    at h₁ h₂ h₃ ⊢
  push_cast at h₁ h₂ h₃ ⊢
  linarith only [h₁, h₂, h₃, h₄, log_two_gt_d9, log_three_lt_d9, log_five_gt_d9]

/-- On [9/4,∞), the linear term dominates the increment in the logarithm. -/
private lemma displacement_monotone {u : ℝ} (hs : 0 < s) (hJ : 9/4 ≤ J) (hJu : J ≤ u) :
    9/4 * log (u / s ^ 2) - u ≤ 9/4 * log (J / s ^ 2) - J := by
  have hJ₀ : 0 < J := by linarith
  have hu := hJ₀.trans_le hJu
  have h := log_le_sub_one_of_pos (div_pos hu hJ₀)
  have h' := mul_le_mul_of_nonneg_left h hJ₀.le
  rw [mul_sub, mul_div_cancel₀ _ hJ₀.ne', mul_one] at h'
  have h'' := mul_le_mul_of_nonneg_right hJ (log_nonneg ((one_le_div hJ₀).mpr hJu))
  rw [log_div hu.ne' hJ₀.ne'] at h' h''
  rw [log_div hu.ne' (by positivity), log_div hJ₀.ne' (by positivity)]
  linarith only [h', h'']

/-- The rate integral is bounded below by the homogeneous comparison u. -/
theorem small_rate (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) (hs' : s ≤ 1) :
    4 * √2 / 3 * √(√m * √n / (√m + √n)) * (s * √s) ≤ rate m n s := by
  refine integrated_rate (rate_zero m n) (rate_continuous hn hnm s)
    (fun t ht => rate_deriv hn hnm ht.1) ?_ (Set.right_mem_Icc.mpr hs.le)
  intro t ht
  have hm := hn.trans hnm
  have hm' : 1 ≤ √m := one_le_sqrt.mpr (by exact_mod_cast hm)
  exact (speed_bounds (show 0 < √m + √n by positivity)
    (show 0 ≤ √m * √n / (√m + √n) by positivity)
    (show (√m + √n)^2 - (√m - √n)^2 =
      4 * (√m * √n / (√m + √n)) * (√m + √n) by field_simp; ring) ht.1
    (by linarith only [ht.2, hs', hm', sqrt_nonneg n])).1

private lemma displacement_scale (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let a := √m * √n / (√m + √n)
    let r := edgeRatio m n s
    2 * s * r ≤ a * (1-r)^2 := by
  intro a r
  obtain ⟨hr, _, hscale⟩ := edgeRatio_spec hn hnm hs
  unfold a
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hscale, mul_nonneg (sq_nonneg s) hr.le]

/-- The homogeneous comparison bounds the displacement J from above. -/
theorem displacement_le_comparison (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    displacement s (edgeRatio m n s) ≤
      4 * √2 / 3 * √(√m * √n / (√m + √n)) * (s * √s) := by
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  have hu := sub_pos.mpr hr'
  have ha : 0 ≤ √m * √n / (√m + √n) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  unfold displacement
  simp only [mul_pow, div_pow, sq_sqrt hr.le, sq_sqrt hs.le, sq_sqrt ha,
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (displacement_scale hn hnm hs) (pow_pos hs 3).le]

/-- The large-J consequence of the logarithmic test. -/
theorem displacement_of_log_test (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 0.61 < edgeRatio m n s) (hJ : 9/4 ≤ displacement s (edgeRatio m n s))
    (htest : let r := edgeRatio m n s
             rate m n s - 5 * s ^ 2 / 8 <
               1 / 2 * log (exp 1 * n * (2 / 3) / (8 * s ^ 2 * √(1 - r ^ 2) * (1 + r) ^ 2))) :
    let J := displacement s (edgeRatio m n s)
    J - 5 * s ^ 2 / 8 < 9 / 4 * log (J / s ^ 2) - 2 := by
  let a := √m * √n / (√m + √n)
  let r := edgeRatio m n s
  obtain ⟨hr₀, hr', _⟩ := edgeRatio_spec hn hnm hs
  obtain ⟨ha, hna⟩ := dimensions hn hnm
  have hb := sub_pos.mpr (pow_lt_one₀ hr₀.le hr' (by decide : 2 ≠ 0))
  have hscale : 3 * s ≤ a * (1 - r^2)^2 := by
    have h₀ : 3 ≤ 2 * r * (1+r)^2 := by
      calc
        _ ≤ 2 * (0.61 : ℝ) * (1+0.61)^2 := by norm_num
        _ ≤ _ := by gcongr
    have h₁ : 2 * s * r ≤ a * (1-r)^2 := displacement_scale hn hnm hs
    linarith only [mul_le_mul_of_nonneg_right h₀ hs.le, mul_le_mul_of_nonneg_right h₁ (sq_nonneg (1+r))]
  have hl := displacement_prefactor hs (lt_of_lt_of_le (by norm_num) ha) hn hna hb hscale hr
  have hmono := displacement_monotone hs hJ (displacement_le_comparison hn hnm hs)
  linarith only [htest, hl, hmono, small_rate hn hnm hs hs']

/-- The spherical estimate with the product (5/6)(4/5) = 2/3 of the
two improvements implies (large:J) for displacements at least 9/4. -/
theorem displacement_test (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 0.61 < edgeRatio m n s) (hJ : 9/4 ≤ displacement s (edgeRatio m n s))
    (hp : exp (-(s ^ 2) / 2) < p)
    (h : let x := (√m + √n + s) ^ 2
         let r := edgeRatio m n s
         let D := √m * √n * (1 / r - r)
         let β := (n + √m * √n / r) / x
         let w := D / x
         let Q := (evolve m (X ^ n)).eval x
         p ^ 2 ≤ (4 * r * exp (s ^ 2 / 4) / (w * D * (1 - r ^ 2) ^ 2)) * (2 * π * exp 1) *
           (√(β / 2)) ^ (2 * n) / (Gamma ((n : ℝ) / 2)) ^ 2 *
           (1 - β) ^ (-(m : ℝ)) * exp (-β * x) * Q * (2 / 3)) :
    let J := displacement s (edgeRatio m n s)
    J - 5 * s ^ 2 / 8 < 9 / 4 * log (J / s ^ 2) - 2 :=
  displacement_of_log_test hn hnm hs hs' hr hJ
    (spherical_log_test hn hnm hs (by norm_num : (0 : ℝ) < 2 / 3) hp h)

end DisplacementRate

section SmallTail

open MeasureTheory ProbabilityTheory NLAlib Real

/-- If a tail violation survives the second-moment test then r > 0.61. -/
lemma ratio_of_violation {s r : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hr : 0 < r) (hb : (1-r^2)^2 < 1 - exp (-(s^2)/2)) : 0.61 < r := by
  have he : 0.6065 ≤ exp (-(s^2)/2) := by
    rw [neg_div, exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, sq (exp _), ← exp_add, add_halves]
    linarith only [exp_one_lt_d9, exp_le_exp.mpr (pow_le_one₀ hs.le hs' (n := 2))]
  by_contra! h
  have h' := pow_le_pow_left₀ (by norm_num : 0 ≤ 1 - (0.61 : ℝ)^2)
    (sub_le_sub_left (pow_le_pow_left₀ hr.le h 2) 1) 2
  linarith only [he, hb, h']

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)

include hn hnm hi hiso hsg

theorem necessary_small (hs : 0 < s) (hs' : s ≤ 1)
    (hp : exp (-(s^2)/2) < μ.real (exceeds A s)) :
    let r := edgeRatio m n s
    let J := displacement s r
    (1-r^2)^2 < 1 - exp (-(s^2)/2) ∧ 0.61 < r ∧
      (9/4 ≤ J → J - 5*s^2/8 < 9/4*log (J/s^2)-2) := by
  intro r J
  have hb : (1-r^2)^2 < 1 - exp (-(s^2)/2) :=
    lt_of_not_ge fun h => hp.not_ge (upper_of_survival hn hnm hi hiso hsg hs h)
  obtain ⟨hr₀, hr', _⟩ := edgeRatio_spec hn hnm hs
  have hr := ratio_of_violation hs hs' hr₀ hb
  have H : 9/4 ≤ J → J - 5*s^2/8 < 9/4*log (J/s^2)-2 := by
    intro hJ
    have hw := (spherical_parameters hn hnm hs).2.2.1
    have hv := (expected_variation_sharp hn hnm hi hiso hsg hs hw hs' (by linarith)
      (nullMeasurable_exceeds hsg) hp).2
    refine displacement_test hn hnm hs hs' hr hJ hp (spherical_test hn hnm hi hiso hsg hs hp ?_)
    exact hv.trans_eq (by ring)
  exact ⟨hb, hr, H⟩

end SmallTail

end SubGaussian.UpperTails
