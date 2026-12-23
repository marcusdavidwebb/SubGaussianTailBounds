import SingularValueBounds.LowerGeometry.MomentBounds

/-! The higher-order mixed moment certificate and positivity of the compression diagonal. -/

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL
open SingularValueBounds.KL.GaussianPower

noncomputable section

set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p β : ι → ℝ}
  {O : Matrix.unitaryGroup ι ℝ} {b : ℝ}

namespace Normalized

lemma lower_coefficient_pos [Nontrivial ι] (hn : Normalized p) (i : ι) :
    0 < p i+p i^2*((∑ j,p j^3)-2*p i) := by
  obtain ⟨j,hj⟩ := exists_ne i
  have hpair := hn.pair_squares_le_one (i := i) (j := j) (Ne.symm hj)
  have hi : p i^2<1 := by linarith only [hpair,sq_pos_of_pos (hn.pos j)]
  have hB := mul_pos (hn.pos i) (sq_pos_of_pos (sub_pos.mpr hi))
  have hm := mul_le_mul_of_nonneg_right (hn.cube_coordinate_lower i) (sq_nonneg (p i))
  nlinarith only [hB,hm]

lemma compression_diagonal_pos [Nontrivial ι] (hn : Normalized p) (i : ι) :
    0 < compressionMatrix p p i i := by
  rw [compression_diag]
  linarith only [hn.lower_coefficient_pos i]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ι → ℝ} {K : ℝ}

/-- A certified higher moment can replace the sixth-moment estimate for the mixed form. -/
theorem lower_mixed_sixth_of_higher (hn : Normalized p)
    (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1≤K)
    {k : ℕ} (hk : 2≤k) {t : ℝ} (ht : 0<t) :
    let a := ∑ i,p i^4
    let v := a-(∑ i,p i^3)^2
    let A := 2-a-v
    let D := (2+a)^2/8
    let U := fun ω => form (fun i=>p i^2) (X ω)
    let S := fun ω => form (fun i=>(compressionMatrix p p^2) i i) (X ω)
    2 * Real.exp (-((k:ℝ)+1)) * (2*((k:ℝ)+1)*K^2)^(k+1) *
      (∏ i ∈ range k, (A+2*D*(i+1:ℝ))) ≤ oddProduct (k+1)*t^k →
    (∫ ω,U ω^2*S ω ∂μ)≤(4/27)*A*t^2 := by
  intro a v A D U S hcert
  let W := fun ω => form (lowerMixedWeight p) (X ω)
  have hD : ∀ i, 0≤lowerMixedWeight p i := hn.lowerMixedWeight_nonneg
  have hs : ∑ i,lowerMixedWeight p i≤A := hn.lowerMixedWeight_sum.le
  have hcap : ∀ i,lowerMixedWeight p i≤D := hn.lowerMixedWeight_cap
  have hcube : (∫ ω,W ω^3 ∂μ)≤A*t^2 :=
    cubic_of_higher hsg hiso hK hD hs (show 0≤D by unfold D; positivity) hcap ht hk hcert
  have hWi : Integrable (fun ω=>W ω^3) μ := (cubic hsg hiso hK hD).1
  have hI : Integrable (fun ω=>U ω^2*S ω) μ := (hn.lower_mixed_sixth hsg hiso hK).1
  have he (ω : Ω) : W ω=U ω+S ω := by
    unfold W U S form lowerMixedWeight
    simp only [add_mul,Finset.sum_add_distrib]
  have hpoint (ω : Ω) : U ω^2*S ω≤(4/27)*W ω^3 := by
    rw [he]
    have hu : 0≤U ω := form_nonneg (fun i=>sq_nonneg _) (X ω)
    have hv : 0≤S ω := form_nonneg hn.compression_sq_diagonal_nonneg (X ω)
    linarith only [mixed_cubic_bound hu hv]
  have hCompare := integral_mono hI (hWi.const_mul (4/27:ℝ)) hpoint
  rw [integral_const_mul] at hCompare
  linarith only [hCompare,hcube]

end Normalized

namespace Compression

lemma trace_sum (h : Compression p β O b) : ∑ i,β i=(∑ i,p i)-(∑ i,p i^3) := by
  have hTrace := h.toNormalized.compression_trace
  rw [h.spec,unitary_conjugate_trace,Matrix.trace_diagonal] at hTrace
  exact hTrace

end Compression
end
end SubGaussian.UnitLower
