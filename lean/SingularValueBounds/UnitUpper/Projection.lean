import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import SingularValueBounds.UnitUpper.Directions
import SingularValueBounds.UnitUpper.SphericalMoments

/-! # Projection along a top singular vector -/

namespace SubGaussian.UpperTails

section AbelDef

noncomputable def abelBeta (ρ g : ℝ) : ℝ := ρ * g / (1 + ρ * g)

noncomputable def abelF (m n : ℕ) (y x : ℝ) : ℝ :=
  y * x - n * Real.log y + m * Real.log (1 - y)

noncomputable def abelQ (u : ℝ) : ℝ := (1 + u)^2 * (2 - u) / 4

end AbelDef

section AbelDensity

/-- The density on the displacement parameter u in the Abel comparison. -/
noncomputable def abelDensity (η u : ℝ) : ℝ :=
  √(1+η) / (Real.pi * (1+u) * √(u-η))

/-- The absolute Jacobian of the map u ↦ β(rᵘ). -/
noncomputable def abelJacobian (ρ r u : ℝ) : ℝ :=
  -(Real.log r) * ρ * r^u / (1+ρ*r^u)^2

end AbelDensity

section AbelKernel

open MeasureTheory Set Real

/-- The comparison kernel for the two spherical integrals, extended by zero. -/
noncomputable def abelKernel (B V y : ℝ) : ℝ :=
  if y < V then √(B-V) / (π * (B-y) * √(V-y)) else 0

variable {a b t B V D : ℝ}

private noncomputable def primitive (a b t : ℝ) : ℝ :=
  arcsin (√(b-a) * t / (√a * √(b-t^2))) / (π * √b)

private lemma primitive_deriv (ha : 0 < a) (hab : a < b) (ht : t^2 < a) :
    HasDerivAt (primitive a b) (√(b-a) / (π * (b-t^2) * √(a-t^2))) t := by
  have hb := ha.trans hab
  have hba := sub_pos.mpr hab
  have hbt := sub_pos.mpr (ht.trans hab)
  have hat := sub_pos.mpr ht
  let u := fun y : ℝ => √(b-a) * y / (√a * √(b-y^2))
  have hu : 1 - (u t)^2 = b * (a-t^2) / (a * (b-t^2)) := by
    unfold u
    rw [div_pow, mul_pow, mul_pow, sq_sqrt hba.le, sq_sqrt ha.le, sq_sqrt hbt.le]
    field_simp
    ring
  have hpos : 0 < 1 - (u t)^2 := hu.symm ▸ (by positivity)
  have h₁ : u t ≠ -1 := by intro h; norm_num [h] at hpos
  have h₂ : u t ≠ 1 := by intro h; norm_num [h] at hpos
  have hs := ((hasDerivAt_pow 2 t).const_sub b).sqrt hbt.ne'
  have hd := ((hasDerivAt_id' t).const_mul √(b-a)).div (hs.const_mul √a) (by positivity)
  have h := ((hasDerivAt_arcsin h₁ h₂).comp t hd).div_const (π * √b)
  convert! h using 1
  rw [hu, sqrt_div (by positivity), sqrt_mul hb.le, sqrt_mul ha.le]
  norm_num
  field_simp
  ring_nf
  rw [sq_sqrt hbt.le, sq_sqrt hb.le]
  ring

private lemma kernel_interval (ha : 0 < a) (hab : a < b) :
    let k := fun t : ℝ => √(b-a) / (π * (b-t^2) * √(a-t^2))
    IntegrableOn k (Ioo (-√a) (√a)) ∧ (∫ t in Ioo (-√a) (√a), k t) = 1 / √b := by
  intro k
  have hb := ha.trans hab
  have hba := sub_pos.mpr hab
  have hle : -√a ≤ √a := neg_le_self (sqrt_nonneg _)
  have ht (t : ℝ) (h : t ∈ Ioo (-√a) (√a)) : t^2 < a :=
    (sq_lt_sq' h.1 h.2).trans_eq (sq_sqrt ha.le)
  have hc : ContinuousOn (primitive a b) (Icc (-√a) (√a)) := by
    have hne (t : ℝ) (h : t ∈ Icc (-√a) (√a)) : √a * √(b-t^2) ≠ 0 := by
      have hbt := sub_pos.mpr (((sq_le_sq' h.1 h.2).trans_eq (sq_sqrt ha.le)).trans_lt hab)
      positivity
    unfold primitive
    fun_prop (disch := assumption)
  have hd : ∀ t ∈ Ioo (-√a) (√a), HasDerivAt (primitive a b) (k t) t :=
    fun t h => primitive_deriv ha hab (ht t h)
  have hpos : ∀ t ∈ Ioo (-√a) (√a), 0 ≤ k t := by
    intro t h
    have hbt := sub_pos.mpr ((ht t h).trans hab)
    unfold k
    positivity
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hpos
  refine ⟨hi.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hi)]
  unfold primitive
  rw [neg_sq, sq_sqrt ha.le, mul_neg, mul_comm √(b-a) √a,
    neg_div, div_self (by positivity), arcsin_one, arcsin_neg_one]
  field_simp
  ring

/-- Integral on a line with squared distance D from the origin. The two
endpoints of the open interval are excluded. -/
theorem abel_kernel_interval (hDV : D < V) (hVB : V < B) :
    let k := fun t : ℝ => √(B-V) / (π * (B-D-t^2) * √(V-D-t^2))
    IntegrableOn k (Ioo (-√(V-D)) (√(V-D))) ∧
      (∫ t in Ioo (-√(V-D)) (√(V-D)), k t) = 1 / √(B-D) := by
  simpa only [sub_sub_sub_cancel_right] using
    (kernel_interval (sub_pos.mpr hDV) (sub_lt_sub_right hVB D))

/-- Integrate the kernel extended by zero on the whole line. -/
theorem abel_kernel_integral (hDV : D < V) (hVB : V < B) :
    Integrable (fun t : ℝ => abelKernel B V (D+t^2)) ∧
      (∫ t : ℝ, abelKernel B V (D+t^2)) = 1 / √(B-D) := by
  let k := fun t : ℝ => √(B-V) / (π * (B-D-t^2) * √(V-D-t^2))
  have he : (fun t : ℝ => abelKernel B V (D+t^2)) =
      (Ioo (-√(V-D)) (√(V-D))).indicator k := by
    funext t
    have hiff : D+t^2 < V ↔ t ∈ Ioo (-√(V-D)) (√(V-D)) := by
      rw [mem_Ioo, ← abs_lt, ← abs_of_nonneg (sqrt_nonneg (V-D)), ← sq_lt_sq,
        sq_sqrt (sub_nonneg.mpr hDV.le)]
      constructor <;> intro h <;> linarith
    simp only [abelKernel, hiff, Set.indicator, k, ← sub_sub]
  obtain ⟨hi, heq⟩ := abel_kernel_interval hDV hVB
  rw [he, integrable_indicator_iff measurableSet_Ioo, integral_indicator measurableSet_Ioo]
  exact ⟨hi, heq⟩

theorem abel_kernel_total (hVB : V < B) (D : ℝ) :
    Integrable (fun t : ℝ => abelKernel B V (D+t^2)) ∧
      (∫ t : ℝ, abelKernel B V (D+t^2)) = if D < V then 1 / √(B-D) else 0 := by
  split
  · exact abel_kernel_integral (by assumption) hVB
  · rename_i h
    have hz (t : ℝ) : abelKernel B V (D+t^2) = 0 :=
      if_neg (by linarith only [h, sq_nonneg t])
    simp [hz]

theorem abelKernel_nonneg (hVB : V < B) (y : ℝ) : 0 ≤ abelKernel B V y := by
  unfold abelKernel
  split
  · rename_i h
    have hy := sub_pos.mpr (h.trans hVB)
    positivity
  · exact le_rfl

theorem measurable_abelKernel (B V : ℝ) : Measurable (abelKernel B V) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) measurable_const

end AbelKernel

section AbelDirection

open scoped Matrix

/-- The Gaussian comparison weight is constant on lines parallel to a
top right singular vector. -/
noncomputable def abelDirection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp ((‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖^2 - (NLAlib.singularValues A 0)^2 * ‖v‖^2) / 2)

end AbelDirection

section AbelLine

open MeasureTheory Real Metric Set

variable {B V D t : ℝ}

/-- On a line whose squared distance from the origin is D, the shell
has length twice the difference of the two positive intercepts. -/
private lemma shell_length (hDV : D < V) (hVB : V < B) (ht : 0 < t) :
    t * (1 + t/(B-V))⁻¹ * (1/√(B-D)) ≤ 2*√(B+t-D) - 2*√(B-D) := by
  let u := √(B+t-D)
  let v := √(B-D)
  have h₀ := sub_pos.mpr hVB
  have hv₀ := sub_pos.mpr (hDV.trans hVB)
  have hv : 0 < v := sqrt_pos.mpr hv₀
  have he : v^2 = B-D := sq_sqrt hv₀.le
  have hu : u^2 = B+t-D := sq_sqrt (by linarith)
  have hvu : v ≤ u := sqrt_le_sqrt (by linarith)
  have h : u ≤ (1 + t/(B-V))*v := by
    calc
      _ ≤ u^2/v := by rw [le_div_iff₀ hv, sq]; exact mul_le_mul_of_nonneg_left hvu (hv.le.trans hvu)
      _ = (1 + t/(B-D))*v := by
        rw [hu, ← he]
        field_simp
        linarith
      _ ≤ _ := by gcongr
  change t * _ * (1/v) ≤ 2*u - 2*v
  rw [← div_eq_mul_inv, mul_one_div, div_le_iff₀ hv, div_le_iff₀ (by positivity)]
  linarith only [hu, he, mul_le_mul_of_nonneg_left (add_le_add h (hvu.trans h))
    (sub_nonneg.mpr hvu)]

/-- Integrate over a complete line, including the case when the line
does not intersect the open ball of squared radius V. -/
theorem abel_line (hVB : V < B) (ht : 0 < t) (D : ℝ) :
    t * (1 + t/(B-V))⁻¹ * (∫ y : ℝ, abelKernel B V (D+y^2)) ≤
      ∫ y : ℝ, (Ioc B (B+t)).indicator (fun _ => (1:ℝ)) (D+y^2) := by
  rw [(abel_kernel_total hVB D).2]
  by_cases hDV : D < V
  · rw [if_pos hDV]
    have hv := sub_pos.mpr (hDV.trans hVB)
    have hu : 0 < B+t-D := by linarith
    let S := closedBall (0:ℝ) (√(B+t-D)) \ closedBall 0 (√(B-D))
    have he : (fun y : ℝ => (Ioc B (B+t)).indicator (fun _ => (1:ℝ)) (D+y^2)) =
        S.indicator (fun _ => (1:ℝ)) := by
      funext y
      have hs : y ∈ S ↔ D+y^2 ∈ Ioc B (B+t) := by
        simp only [S, mem_sdiff, mem_closedBall_zero_iff, le_sqrt (abs_nonneg _) hu.le,
          le_sqrt (abs_nonneg _) hv.le, norm_eq_abs, sq_abs, not_le, mem_Ioc]
        constructor <;> intro h <;> constructor <;> linarith
      simp only [Set.indicator, hs]
    have hsub : closedBall (0:ℝ) (√(B-D)) ⊆ closedBall 0 (√(B+t-D)) :=
      closedBall_subset_closedBall (sqrt_le_sqrt (by linarith))
    rw [he, integral_indicator (measurableSet_closedBall.diff measurableSet_closedBall),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_sdiff hsub measurableSet_closedBall
        measure_closedBall_lt_top.ne, volume_real_closedBall (sqrt_nonneg _),
      volume_real_closedBall (sqrt_nonneg _)]
    exact shell_length hDV hVB ht
  · rw [if_neg hDV, mul_zero]
    exact integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

end AbelLine

section AbelSlice

open MeasureTheory Real Metric NLAlib
open scoped Matrix RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ
variable {m n : ℕ}

/-- Use Lebesgue measure along a unit vector and the induced volume on
the orthogonal complement. The Jacobian is one. -/
private lemma line_coordinates {u : E (Fin n)} (hu : ‖u‖ = 1) :
    let K := Submodule.span ℝ {u}
    MeasurePreserving (fun p : ℝ × Kᗮ => p.1 • u + (p.2 : E (Fin n)))
      (volume.prod volume) volume := by
  intro K
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let e : ℝ ≃ₗᵢ[ℝ] K := {
    toLinearEquiv := LinearEquiv.toSpanNonzeroSingleton ℝ _ u hne
    norm_map' := by
      intro t
      change ‖t • u‖ = ‖t‖
      rw [norm_smul, hu, mul_one] }
  let U := (LinearIsometryEquiv.withLpProdCongr 2 e
    (LinearIsometryEquiv.refl ℝ Kᗮ)).trans K.orthogonalDecomposition.symm
  have h := U.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ Kᗮ)
  exact h

/-- For an eigenvector at the top eigenvalue, subtracting λI kills
both cross terms and the squared coordinate in this direction. -/
private lemma direction_lines (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ u : E (Fin n), ‖u‖ = 1 ∧ ∀ (r : ℝ) (v : E (Fin n)),
      abelDirection A (r • u + v) = abelDirection A v := by
  have h := Matrix.isHermitian_conjTranspose_mul_self A
  obtain ⟨u, hu, heu⟩ := h.exists_norm_eq_one_and_mulVec_eq (k := 0) (by rw [Fintype.card_fin]; exact hn)
  rw [← singularValues_sq] at heu
  refine ⟨WithLp.toLp 2 u, hu, fun r v => ?_⟩
  let N := Aᴴ * A - (singularValues A 0)^2 • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hN : N.IsHermitian := h.sub (isHermitian_real_smul_one _)
  have hker : N *ᵥ (r • u) = 0 := by
    unfold N
    rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      heu, sub_self, smul_zero]
  have hq (w : E (Fin n)) : abelDirection A w = exp (quadForm N w.ofLp / 2) := by
    unfold abelDirection N
    rw [quadForm_sub_left, quadForm_conjTranspose_mul_self, quadForm_smul_left,
      quadForm_one, WithLp.toLp_ofLp]
    rfl
  rw [hq, hq, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp, add_comm,
    quadForm_add_right, hN.star_dotProduct_mulVec_comm v.ofLp (r • u), hker]
  simp [quadForm, hker]

private lemma compare_lines {X Y : Type*} [MeasureSpace X] [MeasureSpace Y] [SFinite (volume : Measure Y)]
    {U : ℝ × Y → X} (hu : MeasurePreserving U (volume.prod volume) volume)
    {F G : X → ℝ} {c : ℝ} (hc : 0 < c) (hF : Measurable F) (h₀ : ∀ v, 0 ≤ F v)
    (hG : Integrable G)
    (h : ∀ z, Integrable (fun r => F (U (r,z))) ∧
      c * (∫ r, F (U (r,z))) ≤ ∫ r, G (U (r,z))) :
    Integrable F ∧ c * (∫ v, F v) ≤ ∫ v, G v := by
  have hg := hu.integrable_comp_of_integrable hG
  have hf : Integrable (F ∘ U) (volume.prod volume) := by
    have hm := hF.comp hu.measurable
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun z => (h z).1, (hg.integral_prod_right.div_const c).mono'
        hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
    refine ae_of_all _ fun z => ?_
    rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.comp_apply, norm_of_nonneg (h₀ _)]
    rw [le_div_iff₀ hc, mul_comm]
    exact (h z).2
  refine ⟨(hu.integrable_comp hF.aestronglyMeasurable).mp hf, ?_⟩
  have he {P : X → ℝ} (hp : Integrable P) :
      (∫ x, P x) = ∫ z, ∫ r, P (U (r,z)) := by
    rw [← integral_prod_symm (fun p => P (U p)) (hu.integrable_comp_of_integrable hp),
      ← integral_map hu.measurable.aemeasurable (f := P) (by rw [hu.map_eq]; exact hp.1), hu.map_eq]
  rw [he ((hu.integrable_comp hF.aestronglyMeasurable).mp hf), he hG, ← integral_const_mul]
  exact integral_mono (hf.integral_prod_right.const_mul c) hg.integral_prod_right (fun z => (h z).2)

/-- Slice the shell along a top right singular vector. The weight does
not depend on the line coordinate, so the scalar inequality applies on
each line. Integrability follows from the same comparison. -/
theorem abel_slice (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {B V t : ℝ} (hV : 0 < V) (hVB : V < B) (ht : 0 < t) :
    Integrable (fun v => abelKernel B V (‖v‖^2) * abelDirection A v) ∧
      t * (1+t/(B-V))⁻¹ * (∫ v, abelKernel B V (‖v‖^2) * abelDirection A v) ≤
        ∫ v in closedBall 0 (√(B+t)) \ closedBall 0 (√B), abelDirection A v := by
  obtain ⟨u, hu, hconst⟩ := direction_lines hn A
  let S := closedBall (0 : E (Fin n)) (√(B+t)) \ closedBall 0 (√B)
  have hS : MeasurableSet S := measurableSet_closedBall.diff measurableSet_closedBall
  have hf : Continuous (abelDirection A) := by
    unfold abelDirection
    simp only [EuclideanSpace.norm_toLp_sq_eq_sum_sq, Matrix.mulVec, dotProduct]
    fun_prop
  have hg : Integrable (S.indicator (abelDirection A)) := by
    apply IntegrableOn.integrable_indicator _ hS
    exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set Set.sdiff_subset
  have hB := hV.trans hVB
  have hBV := sub_pos.mpr hVB
  rw [← integral_indicator hS]
  refine compare_lines (line_coordinates hu) (by positivity)
    (((measurable_abelKernel B V).comp (measurable_norm.pow_const 2)).mul hf.measurable)
    (fun v => mul_nonneg (abelKernel_nonneg hVB _) (exp_pos _).le) hg ?_
  intro z
  let v : E (Fin n) := z
  have ho : ⟪u,v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  have hnorm (r : ℝ) : ‖r • u + v‖^2 = ‖v‖^2 + r^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, ho, norm_smul, hu, norm_eq_abs]
    simp [add_comm]
  have he (r : ℝ) : S.indicator (abelDirection A) (r • u + v) =
      (Set.Ioc B (B+t)).indicator (fun _ => (1:ℝ)) (‖v‖^2 + r^2) * abelDirection A v := by
    have hm : r • u + v ∈ S ↔ ‖v‖^2 + r^2 ∈ Set.Ioc B (B+t) := by
      simp only [S, Set.mem_sdiff, mem_closedBall_zero_iff, le_sqrt (norm_nonneg _) hB.le,
        le_sqrt (norm_nonneg _) (show 0 ≤ B+t by positivity), hnorm, not_le, Set.mem_Ioc, and_comm]
    simp only [Set.indicator, hm, hconst, ite_mul, one_mul, zero_mul]
  change Integrable (fun r : ℝ => abelKernel B V (‖r • u + v‖^2) * abelDirection A (r • u + v)) ∧
    _ * (∫ r : ℝ, abelKernel B V (‖r • u + v‖^2) * abelDirection A (r • u + v)) ≤
      ∫ r : ℝ, S.indicator (abelDirection A) (r • u + v)
  simp_rw [hnorm, hconst, he, integral_mul_const, ← mul_assoc]
  exact ⟨(abel_kernel_total hVB _).1.mul_const _,
    mul_le_mul_of_nonneg_right (abel_line hVB ht _) (exp_pos _).le⟩

end AbelSlice

section AbelPolar

open MeasureTheory NLAlib Metric Real Filter Set
open NormedSpace (normalize norm_smul_normalize)
open scoped Matrix Topology

local notation "E" => EuclideanSpace ℝ
variable {n m : ℕ} {B V t : ℝ}

lemma abel_direction_measurable (A : Matrix (Fin m) (Fin n) ℝ) : Measurable (abelDirection A) := by
  unfold abelDirection
  simp only [EuclideanSpace.norm_toLp_sq_eq_sum_sq, Matrix.mulVec, dotProduct]
  fun_prop

lemma abel_direction_scale (A : Matrix (Fin m) (Fin n) ℝ) (a : ℝ) (v : E (Fin n)) :
    abelDirection A (a • v) =
      exp (a ^ 2 * (‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 - (singularValues A 0) ^ 2 * ‖v‖ ^ 2) / 2) := by
  rw [abelDirection, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  ring_nf

lemma abel_direction_nonpos (A : Matrix (Fin m) (Fin n) ℝ) (v : E (Fin n)) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 - (singularValues A 0) ^ 2 * ‖v‖ ^ 2 ≤ 0 := by
  rw [sub_nonpos, singularValues_zero_eq_specNorm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_mulVec_le A v.ofLp) 2

lemma abel_direction_le (A : Matrix (Fin m) (Fin n) ℝ) (v : E (Fin n)) :
    ‖abelDirection A v‖ ≤ 1 := by
  rw [abelDirection, Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (abel_direction_nonpos A v) (by norm_num)

/-- Average the Gaussian weight after fixing the squared radius. -/
lemma abel_direction_average [Nonempty (Fin n)] (A : Matrix (Fin m) (Fin n) ℝ)
    {y : ℝ} (hy : 0 ≤ y) :
    (∫ v, abelDirection A (√y • v) ∂directionLaw n) =
    exp (-(singularValues A 0)^2 * y / 2) * spherical (directionLaw n) y A := by
  rw [spherical, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [directionLaw_unit (n := n)] with v hv
  rw [abel_direction_scale, sq_sqrt hy, hv, sphericalWeight, ← exp_add]
  ring_nf

lemma abel_kernel_polar (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (h : Integrable (fun v => abelKernel B V (‖v‖^2) * abelDirection A v) volume) :
    (∫ v, abelKernel B V (‖v‖^2) * abelDirection A v) =
    (n:ℝ)/2 * volume.real (closedBall (0 : E (Fin n)) 1) *
      ∫ y in Ioi (0:ℝ), y ^ ((n:ℝ)/2-1) * (abelKernel B V y *
        (exp (-(singularValues A 0)^2 * y / 2) * spherical (directionLaw n) y A)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [integral_polar hn (f := fun v => abelKernel B V (‖v‖^2) * abelDirection A v) (((measurable_abelKernel B V).comp (measurable_norm.pow_const 2)).mul
    (abel_direction_measurable A)) h]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [← abel_direction_average A (show 0 ≤ y from le_of_lt hy)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [directionLaw_unit (n := n)] with v hv
  rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt (le_of_lt hy)]

/-- Bound each shell by freezing the nonincreasing weight at its inner radius. -/
lemma abel_shell_upper (A : Matrix (Fin m) (Fin n) ℝ) (hB : 0 < B) (ht : 0 < t) :
    (∫ v in closedBall 0 (√(B+t)) \ closedBall 0 (√B), abelDirection A v) ≤
    ((B+t)^((n:ℝ)/2) - B^((n:ℝ)/2)) *
      volume.real (closedBall (0 : E (Fin n)) 1) *
      ∫ v, abelDirection A (√B • v) ∂directionLaw n := by
  let f := fun v => abelDirection A (√B • v)
  let U := closedBall (0 : E (Fin n)) (√(B+t))
  let T := closedBall (0 : E (Fin n)) (√B)
  have hU : MeasurableSet U := measurableSet_closedBall
  have hT : MeasurableSet T := measurableSet_closedBall
  have hTU : T ⊆ U := closedBall_subset_closedBall (sqrt_le_sqrt (by linarith))
  have hf : Measurable f := (abel_direction_measurable A).comp (by fun_prop)
  have hI : IntegrableOn (fun v => f (normalize v)) U volume :=
    (integrableOn_const (C := (1:ℝ)) measure_closedBall_lt_top.ne).mono'
      (hf.comp (measurable_normalize n)).aestronglyMeasurable
      (ae_of_all _ fun _ => abel_direction_le _ _)
  have hI' : IntegrableOn (abelDirection A) U volume :=
    (integrableOn_const (C := (1:ℝ)) measure_closedBall_lt_top.ne).mono'
      (abel_direction_measurable A).aestronglyMeasurable (ae_of_all _ (abel_direction_le A))
  refine le_trans (b := ∫ v in U \ T, f (normalize v)) ?_ ?_
  · refine setIntegral_mono_on (hI'.mono_set sdiff_subset) (hI.mono_set sdiff_subset)
      (hU.diff hT) ?_
    intro v hv
    have hnorm : √B < ‖v‖ := lt_of_not_ge (fun h => hv.2 (mem_closedBall_zero_iff.mpr h))
    have he := abel_direction_scale A ‖v‖ (normalize v)
    rw [norm_smul_normalize] at he
    unfold f
    rw [he, abel_direction_scale, exp_le_exp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_right
      (pow_le_pow_left₀ (sqrt_nonneg _) hnorm.le 2) (abel_direction_nonpos A _)) (by norm_num)
  · rw [setIntegral_sdiff hT hI hTU, ball_direction f hf (sqrt_pos.mpr (add_pos hB ht)),
      ball_direction f hf (sqrt_pos.mpr hB)]
    have hh (a : ℝ) (ha : 0 < a) : √a ^ n = a ^ ((n:ℝ)/2) := by
      rw [sqrt_eq_rpow, ← rpow_mul_natCast ha.le]; ring_nf
    rw [hh _ (by positivity), hh _ hB]
    unfold f
    exact le_of_eq (by ring)

end AbelPolar

section AbelProjection

open MeasureTheory NLAlib Real Metric Filter Set
open scoped Matrix Topology

variable {n m : ℕ} {B V : ℝ}
local notation "E" => EuclideanSpace ℝ

/-- Removing the positive shell width in the Cartesian slicing estimate. -/
private lemma shell_limit {d K I : ℝ} (hB : 0 < B)
    (h : ∀ t : ℝ, 0 < t → t * (1+t/(B-V))⁻¹ * I ≤ ((B+t)^d-B^d)*K) :
    I ≤ d * B^(d-1) * K := by
  have hl : Tendsto (fun t => (1+t/(B-V))⁻¹ * I) (𝓝[>] (0:ℝ)) (𝓝 I) := by
    have hh : Tendsto (fun t : ℝ => 1+t/(B-V)) (𝓝[>] 0) (𝓝 1) := by
      have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add (ht.div_const (B-V))
    simpa using (hh.inv₀ one_ne_zero).mul_const I
  have hd : HasDerivAt (fun t => (B+t)^d) (d*B^(d-1)) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add B).rpow_const (p := d)
      (Or.inl (by linarith : B + 0 ≠ 0))
  have hr := hd.tendsto_slope_zero_right.mul_const K
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  simp only [smul_eq_mul, add_zero, zero_add]
  rw [mul_assoc, ← div_eq_inv_mul _ t, le_div_iff₀ ht₀]
  linarith only [h t ht₀]

/-- The radial integrand in the Abel projection bound. -/
noncomputable def abelRadial (A : Matrix (Fin m) (Fin n) ℝ) (B V y : ℝ) :=
  y ^ ((n:ℝ)/2-1) * (abelKernel B V y *
    (exp (-(singularValues A 0)^2 * y / 2) * spherical (directionLaw n) y A))

/-- Abel projection onto the directions orthogonal to a top singular vector. -/
theorem abel_projection (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hV : 0 < V) (hVB : V < B) :
    IntegrableOn (abelRadial A B V) (Ioi 0) volume ∧
    (∫ y in Ioi 0, abelRadial A B V y) ≤
      B ^ ((n:ℝ)/2-1) * (exp (-(singularValues A 0)^2 * B / 2) *
        spherical (directionLaw n) B A) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hB := hV.trans hVB
  let f := fun v => abelKernel B V (‖v‖^2) * abelDirection A v
  let U := closedBall (0 : E (Fin n)) 1
  have hi : Integrable f volume := (abel_slice hn A hV hVB (show (0:ℝ) < 1 by norm_num)).1
  have hm : Measurable f :=
    ((measurable_abelKernel B V).comp (measurable_norm.pow_const 2)).mul (abel_direction_measurable A)
  constructor
  · have h := integrable_radial hn (integrable_polar hn hm hi).integral_prod_left
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy₀ : 0 < y := hy
    dsimp only [abelRadial, f]
    rw [← abel_direction_average A hy₀.le]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [directionLaw_unit (n := n)] with v hv
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt hy₀.le]
  · let d := (n : ℝ)/2
    let K := volume.real U * (∫ v, abelDirection A (√B • v) ∂directionLaw n)
    have hlim : (∫ v, f v) ≤ d * B^(d-1) * K := by
      apply shell_limit (V := V) hB
      intro t ht
      refine (abel_slice hn A hV hVB ht).2.trans ((abel_shell_upper A hB ht).trans_eq ?_)
      unfold d K U
      ring
    have hv : 0 < volume.real U :=
      ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne
    have hid : (∫ v, f v) = d * volume.real U * ∫ y in Ioi 0, abelRadial A B V y :=
      abel_kernel_polar hn A hi
    rw [hid] at hlim
    unfold K at hlim
    rw [abel_direction_average A hB.le] at hlim
    apply le_of_mul_le_mul_left _ (show 0 < d * volume.real U by unfold d; positivity)
    exact hlim.trans_eq (by unfold d; ring)

end AbelProjection

section AbelTransform

open MeasureTheory NLAlib Real Set
open scoped Matrix

variable {m n : ℕ} {x r g ρ u η L : ℝ}

lemma beta_pos_lt (hρ : 0 < ρ) (hg : 0 < g) :
    0 < abelBeta ρ g ∧ abelBeta ρ g < 1 := by
  unfold abelBeta
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma beta_increasing (hρ : 0 < ρ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    abelBeta ρ a < abelBeta ρ b := by
  have hb := ha.trans hab
  unfold abelBeta
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left hab hρ]

lemma measurable_spherical_pair (m n : ℕ) :
    Measurable (fun p : ℝ × Matrix (Fin m) (Fin n) ℝ =>
      spherical (directionLaw n) p.1 p.2) := by
  let f := fun (p : ℝ × Matrix (Fin m) (Fin n) ℝ) v => sphericalWeight p.1 p.2 v
  have hf : Continuous (Function.uncurry f) := by
    simp only [f, sphericalWeight, EuclideanSpace.norm_toLp_sq_eq_sum_sq,
      Matrix.mulVec, dotProduct]
    fun_prop
  exact hf.stronglyMeasurable.integral_prod_right.measurable

lemma measurable_abelL_pair (m n : ℕ) :
    Measurable (fun p : ℝ × Matrix (Fin m) (Fin n) ℝ => abelL p.1 p.2) := by
  let a := √((n:ℝ)/m)
  let b := fun p : ℝ × Matrix (Fin m) (Fin n) ℝ => abelBeta a p.1
  have hb : Measurable b := by unfold b abelBeta; fun_prop
  have hw : Measurable (fun p => (1 - b p)^((m:ℝ)/2)) := by fun_prop
  exact hw.mul ((measurable_spherical_pair m n).comp (hb.prodMk measurable_snd))

lemma abelL_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (hg : 0 < g) : 0 ≤ abelL g A := by
  let ρ := √((n:ℝ)/m)
  have hρ : 0 ≤ ρ := sqrt_nonneg _
  have h : 0 ≤ 1 - ρ*g/(1+ρ*g) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  exact mul_nonneg (rpow_nonneg h _) (integral_nonneg fun _ => (exp_pos _).le)

/-- The exponent and the correction for normalising the spherical average. -/
noncomputable def abelW (m n : ℕ) (r x u : ℝ) : ℝ :=
  let ρ := √((n:ℝ)/m)
  (abelF m n (abelBeta ρ (1/r)) x - abelF m n (abelBeta ρ (r^u)) x)/2

noncomputable def abelCorrection (r u : ℝ) : ℝ :=
  exp (0.9*(r^u)^2 * (1 - √(r*r^u)))

/-- Factor the geometric weight at one radius. -/
lemma abel_factor (A : Matrix (Fin m) (Fin n) ℝ) (hρ : 0 < √((n:ℝ)/m)) (hg : 0 < g) :
    let y := abelBeta √((n:ℝ)/m) g
    y * exp (abelF m n y ((singularValues A 0)^2) / 2) *
      (y ^ ((n:ℝ)/2-1) * (exp (-(singularValues A 0)^2*y/2) * spherical (directionLaw n) y A)) =
    abelL g A := by
  intro y
  obtain ⟨hy, hy'⟩ := beta_pos_lt hρ hg
  change 0 < y at hy
  change y < 1 at hy'
  change _ = (1-y)^((m:ℝ)/2) * spherical (directionLaw n) y A
  rw [rpow_def_of_pos hy, rpow_def_of_pos (sub_pos.mpr hy')]
  have he : exp (abelF m n y ((singularValues A 0)^2) / 2) *
      exp (log y * ((n:ℝ)/2-1)) * exp (-(singularValues A 0)^2*y/2) =
      exp (log (1-y) * ((m:ℝ)/2)) / y := by
    rw [← exp_add, ← exp_add]
    rw [show exp (log (1-y) * ((m:ℝ)/2)) / y =
      exp (log (1-y) * ((m:ℝ)/2) - log y) by rw [exp_sub, exp_log hy]]
    unfold abelF
    ring_nf
  rw [← (eq_div_iff hy.ne').mp he]
  ring_nf

/-- Pass from the Gaussian weight at the actual top eigenvalue to the fixed
threshold x, retaining the sign needed on the entire non-strict event. -/
lemma abel_transfer (A : Matrix (Fin m) (Fin n) ℝ) (hρ : 0 < √((n:ℝ)/m)) (hr : 0 < r)
    (hu : 0 < u) (hru : r^u < 1/r) (hx : x ≤ (singularValues A 0)^2) {V : ℝ}
    (hj : let ρ := √((n:ℝ)/m)
          let B := abelBeta ρ (1/r)
          let y := abelBeta ρ (r^u)
          abelCorrection r u * abelDensity η u ≤ B/y * abelKernel B V y * abelJacobian ρ r u) :
    let ρ := √((n:ℝ)/m)
    let B := abelBeta ρ (1/r)
    let y := abelBeta ρ (r^u)
    let topSq := (singularValues A 0)^2
    abelDensity η u * (exp (abelW m n r x u) * (abelCorrection r u * abelL (r^u) A)) ≤
      B * exp (abelF m n B topSq / 2) *
      (abelJacobian ρ r u * abelRadial A B V y) := by
  intro ρ B y topSq
  have hg := rpow_pos_of_pos hr u
  have hy : 0 < y := (beta_pos_lt hρ hg).1
  have hyB : y < B := beta_increasing hρ hg hru
  have he : exp (abelW m n r x u) ≤ exp (abelF m n B topSq/2)/exp (abelF m n y topSq/2) := by
    rw [← exp_sub, exp_le_exp]
    change (abelF m n B x - abelF m n y x)/2 ≤ _
    unfold abelF topSq
    linarith only [mul_nonneg (sub_nonneg.mpr hyB.le) (sub_nonneg.mpr hx)]
  have hL := abelL_nonneg A hg
  calc
    _ = abelCorrection r u * abelDensity η u * (exp (abelW m n r x u) * abelL (r^u) A) := by ring
    _ ≤ (B/y * abelKernel B V y * abelJacobian ρ r u) *
        (exp (abelF m n B topSq/2)/exp (abelF m n y topSq/2) * abelL (r^u) A) := by
      have hn₀ : 0 ≤ abelCorrection r u * abelDensity η u := by
        unfold abelCorrection abelDensity; positivity
      exact mul_le_mul hj (mul_le_mul_of_nonneg_right he hL) (by positivity) (hn₀.trans hj)
    _ = _ := by
      rw [← abel_factor A hρ hg]
      change _ * ( _ * (y * exp (abelF m n y topSq / 2) * _)) = _
      unfold abelRadial
      field_simp
      unfold y ρ
      ring_nf

end AbelTransform

section AbelJacobian

open Real Set

variable {ρ r η u τ : ℝ}

/-- The map from the comparison parameter to the squared radius reverses
orientation when 0 < r < 1. -/
theorem abelBeta_deriv (hρ : 0 < ρ) (hr : 0 < r) (u : ℝ) :
    HasDerivAt (fun v : ℝ => abelBeta ρ (r^v)) (-(abelJacobian ρ r u)) u := by
  have h := ((hasStrictDerivAt_const_rpow hr u).hasDerivAt).const_mul ρ
  convert! h.div (h.const_add 1) (by positivity) using 1
  unfold abelJacobian
  ring

private lemma sinh_bound {t : ℝ} (ht : 0 ≤ t) : sinh t ≤ t * cosh t := by
  have hm : MonotoneOn (fun x => x * cosh x - sinh x) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f' := fun x => x * sinh x) (by fun_prop) ?_ ?_
    · intro x _
      apply HasDerivAt.hasDerivWithinAt
      convert! ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1
      ring
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      exact mul_nonneg hx' (sinh_nonneg_iff.mpr hx')
  simpa [sub_nonneg] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

/-- Elementary exponential envelopes, using the doubling formula to
control the error in the approximation to the hyperbolic sine. -/
private lemma exp_difference {x : ℝ} (hx : 0 ≤ x) :
    x * exp (-x/2) ≤ 1 - exp (-x) ∧ 1 - exp (-x) ≤ x * exp (-x/2 + x^2/16) := by
  have he : 1 - exp (-x) = 2 * exp (-x/2) * sinh (x/2) := by
    rw [sinh_eq]
    have h₁ : exp (-x/2) * exp (x/2) = 1 := by rw [← exp_add]; ring_nf; simp
    have h₂ : exp (-x/2) * exp (-(x/2)) = exp (-x) := by rw [← exp_add]; ring_nf
    linarith only [h₁, h₂]
  rw [he]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr (show 0 ≤ x/2 by positivity))
      (exp_pos (-x/2)).le]
  · have hc := cosh_pos (x/4)
    have h : sinh (x/2) ≤ x/2 * exp (x^2/16) := calc
      _ = 2 * sinh (x/4) * cosh (x/4) := by rw [← sinh_two_mul]; ring_nf
      _ ≤ 2 * (x/4 * cosh (x/4)) * cosh (x/4) := by gcongr; exact sinh_bound (by positivity)
      _ = x/2 * cosh (x/4)^2 := by ring
      _ ≤ x/2 * exp ((x/4)^2 / 2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (cosh_le_exp_half_sq _) 2) (by positivity)
      _ = _ := by rw [sq (exp _), ← exp_add]; ring_nf
    rw [exp_add]
    linarith only [mul_le_mul_of_nonneg_left h (exp_pos (-x/2)).le]

private lemma exp_sum (x : ℝ) :
    2 * exp (-x/2) ≤ 1 + exp (-x) ∧ 1 + exp (-x) ≤ 2 * exp (-x/2 + x^2/8) := by
  have he : 1 + exp (-x) = 2 * exp (-x/2) * cosh (x/2) := by
    rw [cosh_eq]
    have h₁ : exp (-x/2) * exp (x/2) = 1 := by rw [← exp_add]; ring_nf; simp
    have h₂ : exp (-x/2) * exp (-(x/2)) = exp (-x) := by rw [← exp_add]; ring_nf
    linarith only [h₁, h₂]
  rw [he, exp_add, ← mul_assoc]
  refine ⟨le_mul_of_one_le_right (by positivity) (one_le_cosh _),
    mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  exact (cosh_le_exp_half_sq _).trans_eq (by ring_nf)

private lemma compensation {z p t h : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 3/2)
    (hp : z/2 ≤ 2*p) (ht : 0 ≤ t) (ht' : t ≤ z) (hh : 0 ≤ h) (hh' : h ≤ z) :
    2 * (0.9 * exp (-p)^2 * (1 - √(exp (-z)))) + z^2/8 + t^2/8 + h^2/16 ≤ z := by
  have he : exp (-p)^2 * (1 + z/2) ≤ 1 := by
    rw [sq, ← exp_add, ← neg_add, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
    linarith only [hp, add_one_le_exp (p+p)]
  have hs : 1 - √(exp (-z)) ≤ z/2 := by
    rw [← exp_half]
    linarith only [add_one_le_exp (-z/2)]
  have h₁ : 2 * (0.9 * exp (-p)^2 * (1 - √(exp (-z)))) ≤ z - 5*z^2/16 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + z/2 by positivity)
    have hm := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ exp (-p)^2 * (1+z/2) by positivity)
    linarith only [hm, mul_le_mul_of_nonneg_right he hz, hz,
      mul_nonneg hz (sub_nonneg.mpr hz'), mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz')]
  linarith only [h₁, pow_le_pow_left₀ ht ht' 2, pow_le_pow_left₀ hh hh' 2]

/-- Write z = (1+u)τ and h = (u−η)τ. Bounding the two finite differences
directly avoids dividing by a hyperbolic sine near zero. -/
private lemma density_exp {t p q : ℝ} (ht : 0 < t) (hq : 0 ≤ q) (hp : q < p)
    (hz' : t+p ≤ 3/2) (htp : (t+p)/2 ≤ 2*p) :
    exp (2 * (0.9 * exp (-p)^2 * (1 - √(exp (-(t+p))))) ) *
        (1-exp (-(t+p)))^2 * (1+exp (-t)) * (exp (-q) - exp (-p)) * (t+q) ≤
      (t+p)^2 * (1-exp (-(t+q))) * (1+exp (-p)) * (p-q) := by
  let z := t+p
  let a := t+q
  let h := p-q
  let d := 2 * (0.9 * exp (-p)^2 * (1 - √(exp (-z))))
  have hp₀ := hq.trans_lt hp
  have hz : 0 < z := add_pos ht hp₀
  have ha : 0 < a := add_pos_of_pos_of_nonneg ht hq
  have hh : 0 < h := sub_pos.mpr hp
  have hcomp := compensation hz.le hz' htp ht.le (le_add_of_nonneg_right hp₀.le)
    hh.le (show h ≤ z by unfold h z; linarith)
  have htotal : d + 2*(-z/2 + z^2/16) + (-t/2 + t^2/8) + (-q + (-h/2 + h^2/16)) ≤
      -a/2 + -p/2 := by
    change d + z^2/8 + t^2/8 + h^2/16 ≤ z at hcomp
    unfold z a h at *
    linarith only [hcomp]
  have hdiff : exp (-q) - exp (-p) = exp (-q) * (1-exp (-h)) := by
    rw [mul_sub, mul_one, ← exp_add, show -q + -h = -p by unfold h; ring]
  have hz₀ : 0 ≤ 1-exp (-z) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hh₀ : 0 ≤ 1-exp (-h) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  rw [hdiff]
  calc
    _ ≤ exp d * (z * exp (-z/2 + z^2/16))^2 * (2 * exp (-t/2 + t^2/8)) *
        (exp (-q) * (h * exp (-h/2 + h^2/16))) * a := by
      gcongr
      · exact (exp_difference hz.le).2
      · exact (exp_sum t).2
      · exact (exp_difference hh.le).2
    _ = z^2 * 2 * h * a *
        exp (d + 2*(-z/2 + z^2/16) + (-t/2 + t^2/8) + (-q + (-h/2 + h^2/16))) := by
      rw [two_mul (-z/2 + z^2/16)]
      simp only [exp_add]
      ring
    _ ≤ z^2 * 2 * h * a * exp (-a/2 + -p/2) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr htotal) (by positivity)
    _ = z^2 * (a * exp (-a/2)) * (2 * exp (-p/2)) * h := by rw [exp_add]; ring
    _ ≤ _ := by
      gcongr
      · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
          (exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)))
      · exact (exp_difference ha.le).1
      · exact (exp_sum p).1

private lemma density_square {g h : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hr' : r < 1)
    (hg : 0 < g) (hgh : g < h) (hh : h < 1) (τ : ℝ) :
    let B := abelBeta ρ (1/r)
    let V := abelBeta ρ h
    let y := abelBeta ρ g
    (B / y * abelKernel B V y * (τ*ρ*g / (1+ρ*g)^2))^2 =
      τ^2 * (1-r*h) * (1+ρ*g) / (π^2 * (1-r*g)^2 * (r+ρ) * (h-g)) := by
  intro B V y
  have hh₀ := hg.trans hgh
  have h₀ := sub_pos.mpr hgh
  have h₁ := sub_pos.mpr ((mul_le_of_le_one_left hh₀.le hr'.le).trans_lt hh)
  have h₂ := sub_pos.mpr ((mul_le_of_le_one_left hg.le hr'.le).trans_lt (hgh.trans hh))
  have hB : B = ρ/(r+ρ) := by unfold B abelBeta; field_simp
  have hBV : B-V = ρ*(1-r*h)/((r+ρ)*(1+ρ*h)) := by
    rw [hB]; unfold V abelBeta; field_simp; ring
  have hBy : B-y = ρ*(1-r*g)/((r+ρ)*(1+ρ*g)) := by
    rw [hB]; unfold y abelBeta; field_simp; ring
  have hVy : V-y = ρ*(h-g)/((1+ρ*h)*(1+ρ*g)) := by
    unfold V y abelBeta; field_simp; ring
  have hyl : y < V := sub_pos.mp (by rw [hVy]; positivity)
  have hvl : V < B := sub_pos.mp (by rw [hBV]; positivity)
  rw [abelKernel, if_pos hyl, mul_pow, mul_pow, div_pow √(B-V), sq_sqrt (sub_nonneg.mpr hvl.le),
    mul_pow _ √(V-y), sq_sqrt (sub_nonneg.mpr hyl.le), hBV, hBy, hVy, hB]
  unfold y abelBeta
  field_simp

private lemma density_rpow (hr : 0.61 < r) (hr' : r < 1) (hη : 1/2 ≤ η)
    (hu : η < u) (hu' : u < 2) :
    let g := r^u
    let h := r^η
    exp (2 * (0.9*g^2*(1 - √(r*g)))) * (1-r*g)^2 * (1+r) * (h-g) * (1+η) ≤
      ((-log r)*(1+u))^2 * (1-r*h) * (1+g) * (u-η) := by
  intro g h
  let t := -log r
  have hr₀ : 0 < r := by linarith
  have ht : 0 < t := neg_pos.mpr (log_neg hr₀ hr')
  have ht' : t ≤ 1/2 := by
    have he : 1 ≤ r * exp (1/2) := by
      rw [exp_half]
      have hl : 1.64 ≤ √(exp 1) := by
        rw [le_sqrt (by norm_num) (exp_pos _).le]
        linarith only [exp_one_gt_d9]
      exact le_trans (by norm_num) (mul_le_mul hr.le hl (by norm_num) hr₀.le)
    have hl := log_le_log zero_lt_one he
    rw [log_one, log_mul hr₀.ne' (exp_pos _).ne', log_exp] at hl
    unfold t
    linarith
  have hcomp := density_exp ht (show 0 ≤ η*t by nlinarith)
    (mul_lt_mul_of_pos_right hu ht) (by nlinarith) (by nlinarith)
  have he₀ : exp (-t) = r := by unfold t; rw [neg_neg, exp_log hr₀]
  have he (v : ℝ) : exp (-(v*t)) = r^v := by
    unfold t
    rw [rpow_def_of_pos hr₀]
    ring_nf
  have he' (v : ℝ) : exp (-(t+v*t)) = r * r^v := by rw [neg_add, exp_add, he₀, he]
  rw [he' u, he' η, he₀, he u, he η] at hcomp
  apply le_of_mul_le_mul_right _ ht
  change _ ≤ (t * (1+u))^2 * _ * _ * _ * t
  unfold g h
  linarith only [hcomp]

theorem abelJacobian_pos (hρ : 0 < ρ) (hr : 0 < r) (hr' : r < 1) (u : ℝ) :
    0 < abelJacobian ρ r u := by
  have h := neg_pos.mpr (log_neg hr hr')
  unfold abelJacobian
  positivity

theorem abelBeta_abs_deriv (hρ : 0 < ρ) (hr : 0 < r) (hr' : r < 1) (u : ℝ) :
    |deriv (fun v : ℝ => abelBeta ρ (r^v)) u| = abelJacobian ρ r u := by
  rw [(abelBeta_deriv hρ hr u).deriv, abs_neg, abs_of_pos (abelJacobian_pos hρ hr hr' _)]

/-- The density of the comparison integral covers the cost of replacing
the spherical averages by their normalised versions. -/
theorem abel_jacobian_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hr : 0.61 < r) (hr' : r < 1) (hη : 1/2 ≤ η) (hu : η < u) (hu' : u < 2) :
    let g := r^u
    let B := abelBeta ρ (1/r)
    let V := abelBeta ρ (r^η)
    let y := abelBeta ρ g
    exp (0.9*g^2*(1-√(r*g))) * abelDensity η u ≤
      B / y * abelKernel B V y * abelJacobian ρ r u := by
  intro g B V y
  let h := r^η
  have hr₀ : 0 < r := by linarith
  have hη₀ : 0 < η := by linarith
  have hu₀ := hη₀.trans hu
  have huη := sub_pos.mpr hu
  have hg : 0 < g := rpow_pos_of_pos hr₀ _
  have hgh : g < h := rpow_lt_rpow_of_exponent_gt hr₀ hr' hu
  have hh : h < 1 := rpow_lt_one hr₀.le hr' hη₀
  have hgap := sub_pos.mpr hgh
  have hrg := sub_pos.mpr ((mul_le_of_le_one_left hg.le hr'.le).trans_lt (hgh.trans hh))
  have hrh := sub_pos.mpr
    ((mul_le_of_le_one_left (hg.trans hgh).le hr'.le).trans_lt hh)
  have hVB : V < B := by
    have h₀ : h < 1/r := hh.trans ((one_lt_div hr₀).mpr hr')
    change abelBeta ρ h < abelBeta ρ (1/r)
    have hh₀ := hg.trans hgh
    unfold abelBeta
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_left h₀ hρ]
  have hBy : 0 < B/y := by unfold B y abelBeta; positivity
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hBy.le (abelKernel_nonneg hVB _))
    (abelJacobian_pos hρ hr₀ hr' u).le)
  have hexp (c : ℝ) : exp c ^ 2 = exp (2*c) := by rw [sq, ← exp_add, two_mul]
  unfold abelJacobian
  rw [density_square hρ hr₀ hr' hg hgh hh (-log r), mul_pow (exp _), hexp,
    abelDensity, div_pow, mul_pow _ √(u-η), sq_sqrt (by positivity), sq_sqrt huη.le,
    ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcmp := density_rpow hr hr' hη hu hu'
  have hmono : (1+g)*(r+ρ) ≤ (1+ρ*g)*(1+r) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hρ') hrg.le]
  apply le_of_mul_le_mul_right _ (show 0 < 1+r by positivity)
  have hleft := mul_le_mul_of_nonneg_right hcmp (show 0 ≤ π^2 * (r+ρ) by positivity)
  have hright := mul_le_mul_of_nonneg_left hmono
    (show 0 ≤ π^2 * ((-log r)*(1+u))^2 * (1-r*h) * (u-η) by positivity)
  unfold g h at *
  linarith only [hleft, hright]

end AbelJacobian

section AbelOrder

open MeasureTheory NLAlib Real Set

variable {m n : ℕ} {r x η L : ℝ}

/-- The integrand after changing from squared radius to the displacement
parameter and including the correction for normalising the average. -/
noncomputable def abelIntegrand (r x η u : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  abelDensity η u * (exp (abelW m n r x u) * (abelCorrection r u * abelL (r^u) A))

set_option maxHeartbeats 1200000 in
lemma abelIntegrand_measurable (m n : ℕ) (r x η : ℝ) :
    Measurable (fun p : ℝ × Matrix (Fin m) (Fin n) ℝ => abelIntegrand r x η p.1 p.2) := by
  have hmap : Measurable (fun p : ℝ × Matrix (Fin m) (Fin n) ℝ => (r^p.1,p.2)) := by
    fun_prop
  have hl : Measurable (fun p : ℝ × Matrix (Fin m) (Fin n) ℝ => abelL (r^p.1) p.2) :=
    (measurable_abelL_pair m n).comp hmap
  have hd : Measurable (abelDensity η) := by unfold abelDensity; fun_prop
  have hw : Measurable (abelW m n r x) := by unfold abelW abelF abelBeta; fun_prop
  have hc : Measurable (abelCorrection r) := by unfold abelCorrection; fun_prop
  exact (hd.comp measurable_fst).mul ((hw.exp.comp measurable_fst).mul
    ((hc.comp measurable_fst).mul hl))

lemma abelIntegrand_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (hr : 0 < r)
    (hη : 1/2 ≤ η) {u : ℝ} (hu : η < u) :
    0 ≤ abelIntegrand r x η u A := by
  have hu₀ : 0 < u := by linarith
  have hL := abelL_nonneg A (rpow_pos_of_pos hr u)
  unfold abelIntegrand abelDensity abelCorrection
  positivity

/-- The projection bound holds pointwise. The choice of a top eigenvector
in the slicing argument need not depend measurably on A. -/
theorem abel_order (hn : 1 ≤ n) (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (hr : 0.61 < r) (hr' : r < 1) (hx : x ≤ (singularValues A 0)^2)
    (hη : 1/2 ≤ η) (hL : L ≤ 2) :
    IntegrableOn (fun u => abelIntegrand r x η u A) (Ioo η L) volume ∧
    (∫ u in Ioo η L, abelIntegrand r x η u A) ≤ abelL (1/r) A := by
  let ρ := √((n:ℝ)/m)
  let B := abelBeta ρ (1/r)
  let V := abelBeta ρ (r^η)
  let y := fun u : ℝ => abelBeta ρ (r^u)
  let I := Ioo η L
  let K := B * exp (abelF m n B ((singularValues A 0)^2)/2)
  have hm := hn.trans hnm
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1 := sqrt_le_one.mpr
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hnm))
  have hr₀ : 0 < r := by linarith
  have hr₁ : 1 < 1/r := (one_lt_div hr₀).mpr hr'
  have hB : 0 < B := (beta_pos_lt hρ (one_pos.trans hr₁)).1
  have hV : 0 < V := (beta_pos_lt hρ (rpow_pos_of_pos hr₀ _)).1
  have hK : 0 < K := by unfold K; positivity
  have hyB (u : ℝ) (hu : 0 < u) : r^u < 1/r := (rpow_lt_one hr₀.le hr' hu).trans hr₁
  have hVB : V < B := beta_increasing hρ (rpow_pos_of_pos hr₀ _) (hyB η (by linarith))
  have hys : y '' I ⊆ Ioi (0:ℝ) := by
    rintro _ ⟨u, _, rfl⟩
    exact (beta_pos_lt hρ (rpow_pos_of_pos hr₀ u)).1
  have hy : StrictAnti y := fun a b hab => beta_increasing hρ (rpow_pos_of_pos hr₀ _)
    (rpow_lt_rpow_of_exponent_gt hr₀ hr' hab)
  have hyd : ∀ u ∈ I, HasDerivWithinAt y (-(abelJacobian ρ r u)) I u :=
    fun u _ => (abelBeta_deriv hρ hr₀ u).hasDerivWithinAt
  have hjac (u : ℝ) : |-(abelJacobian ρ r u)| = abelJacobian ρ r u := by
    rw [abs_neg, abs_of_pos (abelJacobian_pos hρ hr₀ hr' _)]
  obtain ⟨hint, hproj⟩ := abel_projection hn A hV hVB
  have hsub := hint.mono_set hys
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hyd hy.injective.injOn
    (abelRadial A B V)
  have hint' := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hyd hy.injective.injOn (abelRadial A B V)).mp hsub
  simp only [hjac, smul_eq_mul] at hchange hint'
  have hle : ∀ u ∈ I, abelIntegrand r x η u A ≤
      K * (abelJacobian ρ r u * abelRadial A B V (y u)) := by
    intro u hu
    have hu₀ : 0 < u := lt_trans (by linarith) hu.1
    exact abel_transfer A hρ hr₀ hu₀ (hyB u hu₀) hx
      (abel_jacobian_bound hρ hρ' hr hr' hη hu.1 (hu.2.trans_le hL))
  have hf : Measurable (fun u => abelIntegrand r x η u A) :=
    (abelIntegrand_measurable m n r x η).comp (measurable_id.prodMk measurable_const)
  have hfi : IntegrableOn (fun u => abelIntegrand r x η u A) I volume := by
    refine (hint'.const_mul K).mono_nonneg hf.aestronglyMeasurable ?_ ?_
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun _ h => abelIntegrand_nonneg A hr₀ hη h.1
    · exact (ae_restrict_mem measurableSet_Ioo).mono hle
  refine ⟨hfi, (setIntegral_mono_on hfi (hint'.const_mul K) measurableSet_Ioo hle).trans ?_⟩
  rw [integral_const_mul, ← hchange]
  have hpos : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ abelRadial A B V z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz₀ : 0 < z := hz
    have hm₀ : 0 ≤ spherical (directionLaw n) z A := integral_nonneg fun _ => (exp_pos _).le
    have hk := abelKernel_nonneg hVB z
    unfold abelRadial
    positivity
  refine (mul_le_mul_of_nonneg_left
    ((setIntegral_mono_set hint hpos (ae_of_all _ hys)).trans hproj) hK.le).trans_eq ?_
  exact abel_factor A hρ (one_pos.trans hr₁)

end AbelOrder

end SubGaussian.UpperTails
