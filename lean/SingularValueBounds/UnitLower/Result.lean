import SingularValueBounds.UnitLower.Analytic
import SingularValueBounds.UnitLower.ApplyTransform
import SingularValueBounds.UnitLower.MiddleTable
import SingularValueBounds.Canonical.RowBridge

/-!
# The unit lower tail

The analytic ranges and the four displacement bands cover every positive
threshold. The strict rounding margin in the slope also handles threshold
zero, without assuming continuity of the law.
-/

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.Canonical MeasureTheory ProbabilityTheory Real
open Check

private lemma in_domain {n m : ℕ} {z : ℝ} (hn : 5 ≤ n) (hn' : √n < 600)
    (hgap : √n+0.42 < √m-z) (hθ : 0.063 < (√n+0.42)/(√m-z)) :
    2.23 ≤ √n ∧ InBox domain (1/√n) ((√n+0.42)/(√m-z)) := by
  have hN : 2.23 ≤ √n := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    linarith only [show 5 ≤ (n:ℝ) by exact_mod_cast hn]
  have h₀ : 0 < √n := by linarith
  have h₁ : 1/600 ≤ 1/√n := one_div_le_one_div_of_le h₀ hn'.le
  have h₂ : 1/√n ≤ 0.45 := (div_le_iff₀ h₀).mpr (by linarith)
  have h₃ : (√n+0.42)/(√m-z) ≤ 1 := (div_le_one (by linarith)).mpr hgap.le
  refine ⟨hN, ?_⟩
  norm_num at h₁ h₂
  constructor <;> norm_num [domain] <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m n : ℕ) (A : Ω → Matrix (Fin m) (Fin n) ℝ) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hA : Measurable A) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)

include hn hnm hA hi hiso hsg

set_option maxHeartbeats 800000 in
private theorem positive {z : ℝ} (hz : 0 < z) (hgap : √n+0.42 < √m-z) :
    μ.real {ω | NLAlib.singularValues (A ω) (n-1) ≤ √m-√n-0.42-z} ≤
      exp (-0.3986*z^2) := by
  let : NeZero n := ⟨by omega⟩
  let X := fun i ω => A ω i
  have hm (i : Fin m) : Measurable (X i) :=
    (measurable_pi_apply i).comp hA
  have h₁ (i : Fin m) :
      NLAlib.IsSubgaussianVector (X i) ⟨(1:ℝ)^2, sq_nonneg 1⟩ μ := by
    have hp : (⟨(1:ℝ)^2, sq_nonneg 1⟩ : NNReal) = 1 := by ext; norm_num
    rw [hp]
    exact hsg i
  have h₂ (i : Fin m) : CentredIsotropic μ (X i) := by
    have h := previousIsCentredIsotropic_of_nla (K := 1) (hm i) (h₁ i) (hiso i)
    exact centredIsotropic_of_coordinates (hm i) h.centred h.isotropic
  have h₃ (i : Fin m) : SubGaussianMGF μ (X i) 1 :=
    subGaussianMGF_of_directions (isSubgaussianVector_iff_previous.mp (h₁ i))
  have he (ω : Ω) : SingularValueBounds.smallestSingularValue (rowMatrix X ω) =
      NLAlib.singularValues (A ω) (n-1) :=
    (smallestSingularValue_eq hn (A ω)).symm.trans (Previous.smallestSingularValue_eq_nla hn _)
  by_cases h : n ≤ 4 ∨ 600 ≤ √n ∨ 1.25 ≤ z ∨ (√n+0.42)/(√m-z) ≤ 0.063
  · simpa only [he] using analytic_lower X hi h₂ h₃ hz hgap h
  push Not at h
  obtain ⟨hn₅,hn',hz',hθ⟩ := h
  obtain ⟨hN,hB⟩ := in_domain hn₅ hn' hgap hθ
  rcases select_band hB hz hz'.le covered1 covered2 covered3 covered4 with
    hs | ⟨γ,v,hv,hpass⟩
  · exact apply_survival hn hnm hi hiso hsg hz hgap hs
  · simpa only [he] using apply_transform X hi h₂ h₃ hnm hN hz hgap hv hpass

/-- Lower tail with a 0.42 displacement and 1.12 slope at unit proxy. -/
theorem lower (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | NLAlib.singularValues (A ω) (n-1) ≤ √m-√n-0.42-1.12*t} ≤
      exp (-(t^2)/2) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp
  by_cases he : √m-√n-0.42-1.12*t < 0
  · have hzero : {ω | NLAlib.singularValues (A ω) (n-1) ≤ √m-√n-0.42-1.12*t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω =>
        he.not_ge ((NLAlib.singularValues_nonneg _ _).trans hω)
    rw [hzero, measureReal_empty]
    exact Real.exp_nonneg _
  -- A strictly smaller internal displacement retains the full requested
  -- rate. In particular rank loss is covered by a positive threshold.
  let z := 1.119999*t
  have hz : 0 < z := by unfold z; positivity
  have hz' : z < 1.12*t := by unfold z; linarith
  have hgap : √n+0.42 < √m-z := by linarith
  have hbound := positive μ m n A hn hnm hA hi hiso hsg hz hgap
  refine le_trans (measureReal_mono ?_) (hbound.trans (Real.exp_le_exp.mpr ?_))
  · exact fun ω hω => le_trans hω (sub_le_sub_left hz'.le _)
  · unfold z
    linarith only [sq_nonneg t]

end SubGaussian.UnitLower
