import SingularValueBounds.LowerGeometry.Diagonal
import SingularValueBounds.LowerGeometry.PowerCaps
import SingularValueBounds.Lower.GaussianAverage
import SingularValueBounds.Lower.Higher
import SingularValueBounds.Scalar.CauchySchwarz

/-! General lower-row moment coefficients at the original scale. -/

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL
open SingularValueBounds.KL.GaussianPower

noncomputable section

set_option maxHeartbeats 1500000

def lowerCubicCoefficient (h v : ℝ) : ℝ :=
  (5/3)*(1+6*h+8*min (h*Real.sqrt h) (h^2+2*v))

def lowerSecondCoefficient (h v : ℝ) : ℝ :=
  min (Real.sqrt (lowerCubicCoefficient h v)) ((5/3)*(1+2*h))

def lowerMixedCoefficient (h v : ℝ) : ℝ :=
  (20/81)*((2-h-v)^3+(6*(2-h-v)+8*((2+h)^2/8))*h*(2-h)^2)

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ι → ℝ} {X : Ω → ι → ℝ} {K : ℝ}

namespace Normalized

theorem lower_unshifted_cubic (hn : Normalized p)
    (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1≤K) :
    let a := ∑ i,p i^4
    let v := a-(∑ i,p i^3)^2
    Integrable (fun ω => form (fun i=>p i^2) (X ω)^3) μ ∧
    (∫ ω, form (fun i=>p i^2) (X ω)^3 ∂μ) ≤
      lowerCubicCoefficient a v * K^4 * (logParameter K)^2 := by
  intro a v
  have hc := cubic hsg hiso hK (d := fun i=>p i^2) (fun i=>sq_nonneg _)
  refine ⟨hc.1,?_⟩
  have hcap := hn.sixth_sum_cap
  simp only [hn.norm,one_pow,← pow_mul,show 2*2=4 by decide,show 2*3=6 by decide] at hc
  unfold lowerCubicCoefficient
  have hN : 0 ≤ 25*(K^2)^2*(logParameter K)^2 := by positivity
  have hh := mul_le_mul_of_nonneg_left hcap (show 0 ≤ 8*(25*(K^2)^2*(logParameter K)^2) by
    positivity)
  nlinarith only [hc.2,hh]

theorem lower_unshifted_second (hn : Normalized p)
    (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1≤K) :
    let a := ∑ i,p i^4
    let v := a-(∑ i,p i^3)^2
    Integrable (fun ω => form (fun i=>p i^2) (X ω)^2) μ ∧
    (∫ ω, form (fun i=>p i^2) (X ω)^2 ∂μ) ≤
      lowerSecondCoefficient a v * K^2 * logParameter K := by
  intro a v
  let U := fun ω => form (fun i=>p i^2) (X ω)
  let R := lowerCubicCoefficient a v
  let B := K^2*logParameter K
  have hKp := zero_lt_one.trans_le hK
  have hL := zero_lt_one.trans_le (one_le_logParameter hK)
  have hB : 0 < B := by unfold B; positivity
  have hsgUnit (u : ι → ℝ) (hu : u ⬝ᵥ u=1) :
      HasSubgaussianMGF (fun ω => u ⬝ᵥ X ω) ⟨K^2,sq_nonneg K⟩ μ := by
    simpa only [hu,mul_one] using hsg.directional u
  have hdir (u : ι → ℝ) (hu : u ⬝ᵥ u=1) :
      (∫ ω,(u ⬝ᵥ X ω)^(2*2) ∂μ) ≤ 5*B := by
    have h := GeneralUpper.scalar_even (hsgUnit u hu) hK ((hiso.second_moment u).trans hu)
      (by decide : 0<(1:ℕ)) (by norm_num : (5:ℝ)^1≤5) (by
        norm_num
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤2) 5
        norm_num [Finset.sum_range_succ,Nat.factorial] at h
        rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
        linarith only [h])
    simpa only [pow_one,mul_assoc,B,show 1+1=2 by decide] using h
  obtain ⟨hUi,hUbound⟩ := average hsg hiso.measurable
    (homogeneous (by decide : 0<(2:ℕ)) hdir) (d := fun i=>p i^2) (fun i=>sq_nonneg _)
  rw [moment_two] at hUbound
  simp only [hn.norm,one_pow,← pow_mul,show 2*2=4 by decide,show oddProduct 2=3 by norm_num [oddProduct]] at hUbound
  have hplain : (∫ ω,U ω^2 ∂μ) ≤ (5/3)*(1+2*a)*B := by
    linarith only [hUbound]
  have hU0 : ∀ ω,0≤U ω := fun ω => form_nonneg (fun i=>sq_nonneg (p i)) (X ω)
  have hUm : Measurable U := by
    have hh := hiso.measurable
    unfold U form
    fun_prop
  obtain ⟨hUc,hCube⟩ := hn.lower_unshifted_cubic hsg hiso hK
  change (∫ ω,U ω^3 ∂μ) ≤ R*K^4*(logParameter K)^2 at hCube
  have hCube' : (∫ ω,U ω^3 ∂μ) ≤ R*B^2 := by
    unfold B
    rw [mul_pow,← pow_mul,show 2*2=4 by decide]
    linarith only [hCube]
  have hR : 0≤R := nonneg_of_mul_nonneg_left
    ((integral_nonneg (fun ω => pow_nonneg (hU0 ω) 3)).trans hCube') (pow_pos hB _)
  have hU1 : (∫ ω,U ω ∂μ)=1 := by
    unfold U
    rw [form_eq_quad (fun i=>p i^2) X,hiso.quadratic_mean,Matrix.trace_diagonal,hn.norm]
  have hUintegrable : Integrable U μ := by
    unfold U
    rw [form_eq_quad (fun i=>p i^2) X]
    exact hiso.quadratic_integrable _
  let f := fun ω => Real.sqrt (U ω)
  let w := fun ω => U ω*Real.sqrt (U ω)
  have hfsq (ω : Ω) : f ω^2=U ω := Real.sq_sqrt (hU0 ω)
  have hwsq (ω : Ω) : w ω^2=U ω^3 := by unfold w; rw [mul_pow,Real.sq_sqrt (hU0 ω)]; ring
  have hfMeas : Measurable f := Real.continuous_sqrt.measurable.comp hUm
  have hwMeas : Measurable w := hUm.mul hfMeas
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfMeas.aestronglyMeasurable).mpr
    (by simpa only [hfsq] using hUintegrable)
  have hw : MemLp w 2 μ := (memLp_two_iff_integrable_sq hwMeas.aestronglyMeasurable).mpr
    (by simpa only [hwsq] using hUc)
  have hCS := integral_mul_sq_le hf hw
  have he (ω : Ω) : f ω*w ω=U ω^2 := by
    unfold w
    rw [mul_comm (U ω),← mul_assoc,← pow_two,hfsq,pow_two]
  simp_rw [he,hfsq,hwsq,hU1,one_mul] at hCS
  have hsqrt : (∫ ω,U ω^2 ∂μ) ≤ Real.sqrt R * B := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hB.le)
    rw [mul_pow,Real.sq_sqrt hR]
    exact hCS.trans hCube'
  refine ⟨hUi,?_⟩
  change (∫ ω,U ω^2 ∂μ)≤lowerSecondCoefficient a v*K^2*logParameter K
  rw [mul_assoc]
  unfold lowerSecondCoefficient
  change _ ≤ min (Real.sqrt R) ((5/3)*(1+2*a))*B
  rcases le_total (Real.sqrt R) ((5/3)*(1+2*a)) with hh | hh
  · simpa only [min_eq_left hh] using hsqrt
  · simpa only [min_eq_right hh] using hplain

theorem lower_mixed_sixth (hn : Normalized p)
    (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1≤K) :
    let a := ∑ i,p i^4
    let v := a-(∑ i,p i^3)^2
    let U := fun ω => form (fun i=>p i^2) (X ω)
    let S := fun ω => form (fun i=>(compressionMatrix p p^2) i i) (X ω)
    Integrable (fun ω => U ω^2*S ω) μ ∧
    (∫ ω,U ω^2*S ω ∂μ)≤lowerMixedCoefficient a v*K^4*(logParameter K)^2 := by
  intro a v U S
  let d := lowerMixedWeight p
  let A := 2-a-v
  let D := (2+a)^2/8
  let W := fun ω => form d (X ω)
  have hU0 (ω : Ω) : 0≤U ω := form_nonneg (fun i=>sq_nonneg _) (X ω)
  have hS0 (ω : Ω) : 0≤S ω := form_nonneg (hn.compression_sq_diagonal_nonneg) (X ω)
  have he (ω : Ω) : W ω = U ω+S ω := by
    unfold W U S d form lowerMixedWeight
    simp only [add_mul,Finset.sum_add_distrib]
  have hD (i : ι) : 0≤d i := hn.lowerMixedWeight_nonneg i
  have hs : ∑ i,d i=A := hn.lowerMixedWeight_sum
  have hA0 : 0≤A := (Finset.sum_nonneg (fun i _ => hD i)).trans_eq hs
  have hsq : ∑ i,(d i)^2≤a*(2-a)^2 := hn.lowerMixedWeight_square
  have hcu : ∑ i,(d i)^3≤D*(a*(2-a)^2) := hn.lowerMixedWeight_cube
  obtain ⟨hWi,hWb⟩ := cubic hsg hiso hK hD
  have hpoint (ω : Ω) : U ω^2*S ω≤(4/27)*W ω^3 := by
    rw [he]
    linarith only [mixed_cubic_bound (hU0 ω) (hS0 ω)]
  have hmeas : Measurable (fun ω => U ω^2*S ω) := by
    have hXm := hiso.measurable
    unfold U S form
    fun_prop
  have hPos (ω : Ω) : 0≤U ω^2*S ω := mul_nonneg (sq_nonneg _) (hS0 ω)
  have hI : Integrable (fun ω => U ω^2*S ω) μ := by
    apply (hWi.const_mul (4/27:ℝ)).mono' hmeas.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (hPos ω)]
    exact hpoint ω
  refine ⟨hI,?_⟩
  have hCompare := integral_mono hI (hWi.const_mul (4/27:ℝ)) hpoint
  rw [integral_const_mul] at hCompare
  rw [hs] at hWb
  have hBound := mul_le_mul_of_nonneg_left hsq (show 0≤6*A by positivity)
  have hScale : 0≤25*(K^2)^2*(logParameter K)^2 := by positivity
  unfold lowerMixedCoefficient
  change _ ≤ (20/81)*(A^3+(6*A+8*D)*a*(2-a)^2)*K^4*(logParameter K)^2
  nlinarith only [hCompare,hWb,
    mul_le_mul_of_nonneg_left hBound hScale,
    mul_le_mul_of_nonneg_left hcu (show 0≤8*(25*(K^2)^2*(logParameter K)^2) by positivity)]

end Normalized

end
end SubGaussian.UnitLower
