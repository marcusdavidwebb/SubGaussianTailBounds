import SingularValueBounds.LowerGeometry.HigherMixed
import SingularValueBounds.Lower.MomentRatio

/-! Improved high-moment bounds using the corrected Gaussian moment ratios. -/

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix

namespace SingularValueBounds.KL.GaussianPower

noncomputable section

set_option maxHeartbeats 1300000

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {K : ℝ}

omit [DecidableEq ι] in
theorem moment_bound_of_ratios {d : ι → ℝ} (hd : ∀ i, 0≤d i)
    {a D c a₀ a₂ : ℝ} (ha : ∑ i,d i≤a) (ha₀ : a₀≤∑ i,d i)
    (hmax : ∀ i,d i≤D) (hD : 0≤D) (ha₂ : ∑ i,(d i)^2≤a₂)
    (hc0 : 0≤c) (hc : c≤max 0 (D*a₀-a₂))
    (k : ℕ) (q : ℕ → ℝ) (hq₁ : q 1=a)
    (hq : ∀ j : ℕ, 1≤j → j≤k+1 → 0<q j)
    (hstep : ∀ j : ℕ, 1≤j → j≤k →
      (a+2*(j:ℝ)*D-q (j+1))*q j≤2*(j:ℝ)*c) :
    moment d (k+1)≤a*(∏ i ∈ range k, q (i+2)) := by
  have hcsum : (∑ i,(d i)^2)≤D*(∑ i,d i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      nlinarith only [mul_le_mul_of_nonneg_right (hmax i) (hd i)]
  have hcorrection : c≤D*(∑ i,d i)-(∑ i,(d i)^2) := by
    apply hc.trans
    apply max_le (sub_nonneg.mpr hcsum)
    exact sub_le_sub (mul_le_mul_of_nonneg_left ha₀ hD) ha₂
  have hratio (i : ℕ) (hi : i≤k) : moment d (i+1)≤q (i+1)*moment d i := by
    induction i with
    | zero => simpa only [zero_add,moment_one,moment_zero,hq₁,mul_one] using ha
    | succ i ih =>
      have hstep' := hstep (i+1) (by omega) (by omega)
      push_cast at hstep'
      exact ratio_step hd ha hmax hc0 hcorrection
        (hq (i+1) (by omega) (by omega)) (ih (by omega)) hstep'
  have hprod (i : ℕ) (hi : i≤k) : moment d (i+1)≤a*(∏ j∈range i,q (j+2)) := by
    induction i with
    | zero => simpa only [zero_add,moment_one,Finset.range_zero,Finset.prod_empty,mul_one] using ha
    | succ i ih =>
      have hr := hratio (i+1) hi
      have hp := mul_le_mul_of_nonneg_left (ih (by omega)) (hq (i+2) (by omega) (by omega)).le
      refine hr.trans (hp.trans_eq ?_)
      rw [Finset.prod_range_succ]
      ring
  exact hprod k le_rfl

theorem cubic_of_ratios (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1≤K)
    {d : ι → ℝ} (hd : ∀ i, 0≤d i) {a D c a₀ a₂ : ℝ}
    (ha : ∑ i,d i≤a) (ha₀ : a₀≤∑ i,d i) (hmax : ∀ i,d i≤D) (hD : 0≤D)
    (ha₂ : ∑ i,(d i)^2≤a₂) (hc0 : 0≤c) (hc : c≤max 0 (D*a₀-a₂))
    {k : ℕ} (hk : 2≤k) (q : ℕ → ℝ) (hq₁ : q 1=a)
    (hq : ∀ j : ℕ, 1≤j → j≤k+1 → 0<q j)
    (hstep : ∀ j : ℕ, 1≤j → j≤k →
      (a+2*(j:ℝ)*D-q (j+1))*q j≤2*(j:ℝ)*c)
    {t : ℝ} (ht : 0<t)
    (hcert : 2*Real.exp (-((k:ℝ)+1))*(2*((k:ℝ)+1)*K^2)^(k+1) *
      (∏ i∈range k,q (i+2)) ≤ oddProduct (k+1)*t^k) :
    (∫ ω,form d (X ω)^3 ∂μ)≤a*t^2 := by
  obtain ⟨hi,hh⟩ := higher hsg hiso hK hd (show 0<k by omega)
  have ha0 : 0≤a := (Finset.sum_nonneg fun i _ => hd i).trans ha
  have hmean : (∫ ω,form d (X ω) ∂μ)≤a := by
    rw [form_eq_quad d X,hiso.quadratic_mean,Matrix.trace_diagonal]
    exact ha
  have hI : Integrable (fun ω=>form d (X ω)) μ := by
    rw [form_eq_quad d X]
    exact hiso.quadratic_integrable _
  refine power_interpolation hk (fun ω=>form_nonneg hd (X ω)) hI (cubic hsg hiso hK hd).1
    hi ht hmean ?_
  apply (mul_le_mul_iff_right₀ (oddProduct_pos (k+1))).mp
  let C := 2*Real.exp (-((k:ℝ)+1))*(2*((k:ℝ)+1)*K^2)^(k+1)
  have hC : 0≤C := by unfold C; positivity
  have hB := moment_bound_of_ratios hd ha ha₀ hmax hD ha₂ hc0 hc k q hq₁ hq hstep
  have h := mul_le_mul_of_nonneg_left hB hC
  change oddProduct (k+1)*(∫ ω,form d (X ω)^(k+1) ∂μ) ≤ C*moment d (k+1) at hh
  linarith only [hh,h,mul_le_mul_of_nonneg_left hcert ha0]

end
end SingularValueBounds.KL.GaussianPower

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL
open SingularValueBounds.KL.GaussianPower

noncomputable section

set_option maxHeartbeats 1400000

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ι → ℝ} {X : Ω → ι → ℝ} {K : ℝ}

namespace Normalized

theorem lower_unshifted_cubic_of_ratios (hn : Normalized p)
    (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1≤K)
    {a D c a₀ a₂ : ℝ} (ha : (∑ i,p i^2)≤a) (ha₀ : a₀≤∑ i,p i^2)
    (hmax : ∀ i,p i^2≤D) (ha₂ : ∑ i,(p i^2)^2≤a₂)
    (hc0 : 0≤c) (hc : c≤max 0 (D*a₀-a₂))
    {k : ℕ} (hk : 2≤k) (q : ℕ → ℝ) (hq₁ : q 1=a)
    (hq : ∀ j : ℕ, 1≤j → j≤k+1 → 0<q j)
    (hstep : ∀ j : ℕ, 1≤j → j≤k →
      (a+2*(j:ℝ)*D-q (j+1))*q j≤2*(j:ℝ)*c)
    {t : ℝ} (ht : 0<t)
    (hcert : 2*Real.exp (-((k:ℝ)+1))*(2*((k:ℝ)+1)*K^2)^(k+1) *
      (∏ i∈range k,q (i+2)) ≤ oddProduct (k+1)*t^k) :
    (∫ ω,form (fun i=>p i^2) (X ω)^3 ∂μ)≤a*t^2 := by
  have hne : (univ : Finset ι).Nonempty := by
    by_contra! hn'
    have hz := hn.norm
    simp [hn'] at hz
  obtain ⟨i, _⟩ := hne
  exact cubic_of_ratios hsg hiso hK (fun i=>sq_nonneg (p i)) ha ha₀ hmax
    ((sq_nonneg (p i)).trans (hmax i)) ha₂ hc0 hc hk q hq₁ hq hstep ht hcert

theorem lower_mixed_sixth_of_ratios (hn : Normalized p)
    (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1≤K)
    {a D c a₀ a₂ : ℝ} (ha : (∑ i,lowerMixedWeight p i)≤a)
    (ha₀ : a₀≤∑ i, lowerMixedWeight p i) (hmax : ∀ i,lowerMixedWeight p i≤D)
    (ha₂ : ∑ i,(lowerMixedWeight p i)^2≤a₂)
    (hc0 : 0≤c) (hc : c≤max 0 (D*a₀-a₂))
    {k : ℕ} (hk : 2≤k) (q : ℕ → ℝ) (hq₁ : q 1=a)
    (hq : ∀ j : ℕ, 1≤j → j≤k+1 → 0<q j)
    (hstep : ∀ j : ℕ, 1≤j → j≤k →
      (a+2*(j:ℝ)*D-q (j+1))*q j≤2*(j:ℝ)*c)
    {t : ℝ} (ht : 0<t)
    (hcert : 2*Real.exp (-((k:ℝ)+1))*(2*((k:ℝ)+1)*K^2)^(k+1) *
      (∏ i∈range k,q (i+2)) ≤ oddProduct (k+1)*t^k) :
    let U := fun ω => form (fun i=>p i^2) (X ω)
    let S := fun ω => form (fun i=>(compressionMatrix p p^2) i i) (X ω)
    (∫ ω,U ω^2*S ω ∂μ)≤(4/27)*a*t^2 := by
  intro U S
  have hne : (univ : Finset ι).Nonempty := by
    by_contra! hn'
    have hz := hn.norm
    simp [hn'] at hz
  obtain ⟨i, _⟩ := hne
  let W := fun ω=>form (lowerMixedWeight p) (X ω)
  have hD := (hn.lowerMixedWeight_nonneg i).trans (hmax i)
  have hCube : (∫ ω,W ω^3 ∂μ)≤a*t^2 :=
    cubic_of_ratios hsg hiso hK hn.lowerMixedWeight_nonneg ha ha₀ hmax hD ha₂ hc0 hc
      hk q hq₁ hq hstep ht hcert
  have hWi : Integrable (fun ω=>W ω^3) μ := (cubic hsg hiso hK hn.lowerMixedWeight_nonneg).1
  have hI : Integrable (fun ω=>U ω^2*S ω) μ := (hn.lower_mixed_sixth hsg hiso hK).1
  have hW (ω : Ω) : W ω=U ω+S ω := by
    unfold W U S form lowerMixedWeight
    simp only [add_mul,Finset.sum_add_distrib]
  have hpoint (ω : Ω) : U ω^2*S ω≤(4/27)*W ω^3 := by
    rw [hW]
    have hu : 0≤U ω := form_nonneg (fun i=>sq_nonneg _) (X ω)
    have hv : 0≤S ω := form_nonneg hn.compression_sq_diagonal_nonneg (X ω)
    linarith only [mixed_cubic_bound hu hv]
  have hi := integral_mono hI (hWi.const_mul (4/27:ℝ)) hpoint
  rw [integral_const_mul] at hi
  linarith only [hi,hCube]

end Normalized
end
end SubGaussian.UnitLower
