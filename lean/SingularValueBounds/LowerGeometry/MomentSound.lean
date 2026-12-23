import SingularValueBounds.LowerGeometry.MomentCertificate
import SingularValueBounds.LowerGeometry.MomentEndpoints

/-! Soundness of the finite lower moment check at the original row scale. -/

open Finset Matrix Set MeasureTheory
open scoped BigOperators Matrix

namespace SubGaussian.UnitLower.LowerMomentCertificate

open SingularValueBounds SingularValueBounds.KL
open SingularValueBounds.KL.GaussianPower

noncomputable section

set_option maxHeartbeats 2000000

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ι → ℝ} {X : Ω → ι → ℝ} {K : ℝ}

private lemma sixth_bound {box : Box} {w : Witness} {a v : ℝ}
    (ha0 : 0≤a) (ha : a≤val (hHi box)) (hv : v≤val box.vHi)
    (hw : hHi box*scale≤w.sqrtH^2) :
    min (a*Real.sqrt a) (a^2+2*v) ≤ val (sixthCap box w) := by
  have hroot := (Real.sqrt_le_sqrt ha).trans (checked_sqrt hw)
  have hUpper : a*Real.sqrt a ≤ val (up (hHi box) w.sqrtH) :=
    (mul_le_mul ha hroot (Real.sqrt_nonneg _) (val_nonneg _)).trans (up_sound _ _)
  have hUpper' : a^2+2*v≤val (up (hHi box) (hHi box)+2*box.vHi) := by
    have hsq := pow_le_pow_left₀ ha0 ha 2
    have h := up_sound (hHi box) (hHi box)
    simp only [val_add,val_mul_nat,Nat.cast_ofNat]
    nlinarith only [h,hsq,hv]
  unfold sixthCap
  rcases le_total (up (hHi box) w.sqrtH) (up (hHi box) (hHi box)+2*box.vHi) with hh|hh
  · rw [min_eq_left hh]
    exact (min_le_left _ _).trans hUpper
  · rw [min_eq_right hh]
    exact (min_le_right _ _).trans hUpper'

private lemma checkedR_closed {box : Box} {r : Bounds} {w : Witness}
    (h : 5*(scale+6*hHi box+8*sixthCap box w)≤3*r.R)
    {a v : ℝ} (ha0 : 0≤a) (ha : a≤val (hHi box)) (hv : v≤val box.vHi)
    (hw : hHi box*scale≤w.sqrtH^2) :
    lowerCubicCoefficient a v≤val r.R := by
  have hn := val_le h
  simp only [val_add,val_mul_nat,val_scale,Nat.cast_ofNat] at hn
  have h6 := sixth_bound ha0 ha hv hw
  unfold lowerCubicCoefficient
  linarith only [hn,ha,h6]

private lemma checkedW_closed {box : Box} {r : Bounds}
    (h : 20*(mixedCube (mixedTraceHi box)+up (6*mixedTraceHi box+8*mixedCap box)
      (mixedSecond box))≤81*r.W)
    {a v : ℝ}
    (hA0 : 0≤2-a-v) (hA : 2-a-v≤val (mixedTraceHi box))
    (hD : (2+a)^2/8≤val (mixedCap box))
    (ha0 : 0≤a) (hS : a*(2-a)^2≤val (mixedSecond box)) :
    lowerMixedCoefficient a v≤val r.W := by
  let A := val (mixedTraceHi box)
  let D := val (mixedCap box)
  let S := val (mixedSecond box)
  have hn := val_le h
  simp only [val_add,val_mul_nat,Nat.cast_ofNat] at hn
  have hC := up_sound (mixedTraceHi box) (up (mixedTraceHi box) (mixedTraceHi box))
  have hS' : A^2≤val (up (mixedTraceHi box) (mixedTraceHi box)) := by
    simpa only [A,pow_two] using up_sound (mixedTraceHi box) (mixedTraceHi box)
  have hCube : (2-a-v)^3≤val (mixedCube (mixedTraceHi box)) := by
    unfold mixedCube
    refine (pow_le_pow_left₀ hA0 hA 3).trans ?_
    change A^3≤_
    have ha := mul_le_mul_of_nonneg_left hS' (val_nonneg (mixedTraceHi box))
    nlinarith only [ha,hC]
  have hMix := up_sound (6*mixedTraceHi box+8*mixedCap box) (mixedSecond box)
  simp only [val_add,val_mul_nat,Nat.cast_ofNat] at hMix
  have hcap : (6*(2-a-v)+8*((2+a)^2/8))*a*(2-a)^2 ≤
      val (up (6*mixedTraceHi box+8*mixedCap box) (mixedSecond box)) := by
    have hpos : 0≤a*(2-a)^2 := mul_nonneg ha0 (sq_nonneg _)
    have hcoef : 6*(2-a-v)+8*((2+a)^2/8)≤6*A+8*D := by linarith only [hA,hD]
    have hh := mul_le_mul hcoef hS hpos (show 0≤6*A+8*D by
      exact add_nonneg (mul_nonneg (by norm_num) (val_nonneg _))
        (mul_nonneg (by norm_num) (val_nonneg _)))
    nlinarith only [hh,hMix]
  unfold lowerMixedCoefficient
  linarith only [hn,hCube,hcap]

private lemma second_of_cubic (hn : Normalized p) (hsg : SubGaussianMGF μ X K)
    (hiso : CentredIsotropic μ X) (hK : 1≤K) {R M : ℝ}
    (hM : 0≤M) (hmr : R≤M^2)
    (hcube : (∫ ω,form (fun i=>p i^2) (X ω)^3 ∂μ)≤R*K^4*(logParameter K)^2) :
    (∫ ω,form (fun i=>p i^2) (X ω)^2 ∂μ)≤M*K^2*logParameter K := by
  let U := fun ω=>form (fun i=>p i^2) (X ω)
  let f := fun ω=>Real.sqrt (U ω)
  let g := fun ω=>U ω*Real.sqrt (U ω)
  have hU0 (ω : Ω) : 0≤U ω := form_nonneg (fun i=>sq_nonneg _) (X ω)
  have hUm : Measurable U := by unfold U form; have hh := hiso.measurable; fun_prop
  have h0 : Integrable U μ := by
    unfold U
    rw [form_eq_quad]
    exact hiso.quadratic_integrable _
  have h1 : (∫ ω,U ω ∂μ)=1 := by
    unfold U
    rw [form_eq_quad,hiso.quadratic_mean,Matrix.trace_diagonal,hn.norm]
  have he₁ (ω : Ω) : f ω^2=U ω := Real.sq_sqrt (hU0 ω)
  have he₂ (ω : Ω) : g ω^2=U ω^3 := by unfold g; rw [mul_pow,Real.sq_sqrt (hU0 ω)]; ring
  have he₃ (ω : Ω) : f ω*g ω=U ω^2 := by
    unfold g
    rw [mul_comm (U ω),← mul_assoc,← pow_two,he₁,pow_two]
  have hfM : Measurable f := Real.continuous_sqrt.measurable.comp hUm
  have hgM : Measurable g := hUm.mul hfM
  have hf := (memLp_two_iff_integrable_sq hfM.aestronglyMeasurable).mpr
    (by simpa only [he₁] using h0)
  have hg := (memLp_two_iff_integrable_sq hgM.aestronglyMeasurable).mpr
    (by simpa only [he₂] using (hn.lower_unshifted_cubic hsg hiso hK).1)
  have hCS := integral_mul_sq_le hf hg
  simp_rw [he₁,he₂,he₃,h1,one_mul] at hCS
  have hL : 0<logParameter K := zero_lt_one.trans_le (one_le_logParameter hK)
  apply le_of_sq_le_sq _ (by positivity)
  change (∫ ω,U ω^2 ∂μ)^2≤_
  rw [mul_pow,mul_pow,← pow_mul,show 2*2=4 by decide]
  exact hCS.trans (hcube.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmr (pow_nonneg (zero_le_one.trans hK) _)) (sq_nonneg _)))

theorem sound {band : ExpBand} {box : Box} {r : Bounds} {w : Witness}
    (hb : band.Valid) (hc : check band box r w=true)
    (hn : Normalized p) (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1≤K)
    (hm : (∑ i,p i^3)∈Icc (val box.mLo) (val box.mHi))
    (hv : (∑ i,p i^4)-(∑ i,p i^3)^2∈Icc (val box.vLo) (val box.vHi))
    (hu : 1/logParameter K∈Icc (val band.uLo) (val band.uHi)) :
    let U := fun ω=>form (fun i=>p i^2) (X ω)
    let S := fun ω=>form (fun i=>(compressionMatrix p p^2) i i) (X ω)
    (∫ ω,U ω^2 ∂μ)≤val r.M*K^2*logParameter K ∧
    (∫ ω,U ω^3 ∂μ)≤val r.R*K^4*(logParameter K)^2 ∧
    (∫ ω,U ω^2*S ω ∂μ)≤val r.W*K^4*(logParameter K)^2 := by
  intro U S
  let a := ∑ i,p i^4
  let v := a-(∑ i,p i^3)^2
  let L := logParameter K
  obtain ⟨hAl,hAh⟩ := quartic_bounds hn hm hv
  have ha0 : 0≤a := Finset.sum_nonneg fun i _=>pow_nonneg (hn.pos i).le _
  have hK0 := zero_lt_one.trans_le hK
  have hL := zero_lt_one.trans_le (one_le_logParameter hK)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hSqrt,hM⟩,hR⟩,hW⟩ := hc
  have hR' : (∫ ω,U ω^3 ∂μ)≤val r.R*K^4*L^2 := by
    by_cases hk : w.kR=0
    · simp only [checkR,hk,if_true,decide_eq_true_eq] at hR
      have hCoef := checkedR_closed hR ha0 hAh hv.2 hSqrt
      exact (hn.lower_unshifted_cubic hsg hiso hK).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (pow_nonneg hK0.le _)) (sq_nonneg _))
    · simp only [checkR,hk,if_false] at hR
      let C := correction w.sqrtH scale (hHi box)
      let t := K^2*L*Real.sqrt ((r.R:ℝ)/scale)
      obtain ⟨ht,hfinal⟩ := higher_certificate hb hR hK hu
      have hData := hR
      simp only [higherCheck,Bool.and_eq_true,decide_eq_true_eq] at hData
      obtain ⟨⟨⟨hu0,ha,hP,hk2,hk31,hnR,hdR⟩,_⟩,_⟩ := hData
      have htop (i : ι) : p i^2≤val w.sqrtH := by
        have hx : (p i)^4≤a := Finset.single_le_sum (fun j _=>pow_nonneg (hn.pos j).le _) (Finset.mem_univ i)
        apply (sq_le_sq₀ (sq_nonneg _) (val_nonneg _)).mp
        rw [← pow_mul,show 2*2=4 by decide]
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (checked_sqrt hSqrt) 2
        rw [Real.sq_sqrt (val_nonneg (hHi box))] at hsq
        exact hx.trans (hAh.trans hsq)
      have hs : (∑ i,(p i^2)^2)≤val (hHi box) := by
        simpa only [← pow_mul,show 2*2=4 by decide] using hAh
      have hStep := hn.lower_unshifted_cubic_of_ratios hsg hiso hK
        (a:=val scale) (D:=val w.sqrtH) (c:=val C) (a₀:=val scale) (a₂:=val (hHi box))
        (by rw [val_scale,hn.norm]) (by rw [val_scale,hn.norm]) htop hs
        (val_nonneg _) (val_correction _ _ _) hk2 (q scale w.sqrtH C) (q_one _ _ _)
        (q_pos ha hP) (fun j hj _=>q_step scale w.sqrtH C j hj) ht hfinal
      change _≤val scale*t^2 at hStep
      unfold t at hStep
      have hRR : (Real.sqrt ((r.R:ℝ)/scale))^2=val r.R :=
        Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) scale_pos_real.le)
      rw [val_scale,one_mul,mul_pow,mul_pow,hRR,
        ← pow_mul,show 2*2=4 by decide] at hStep
      linarith only [hStep]
  have hW' : (∫ ω,U ω^2*S ω ∂μ)≤val r.W*K^4*L^2 := by
    obtain ⟨hTraceLo,hTraceHi⟩ := mixed_trace_bounds hn hAl hAh hv
    obtain ⟨hMax,hSecond⟩ := mixed_weight_caps hn hAl hAh
    by_cases hk : w.kW=0
    · simp only [checkW,hk,if_true,decide_eq_true_eq] at hW
      have hA0 : 0≤2-a-v := by
        have h := Finset.sum_nonneg (s := Finset.univ) fun i _=>hn.lowerMixedWeight_nonneg i
        rwa [hn.lowerMixedWeight_sum] at h
      have hA : 2-a-v≤val (mixedTraceHi box) := by rwa [hn.lowerMixedWeight_sum] at hTraceHi
      have hD : (2+a)^2/8≤val (mixedCap box) := by
        have hstep := val_ceilDiv (n:=up (2*scale+hHi box) (2*scale+hHi box)) (by decide : 0<8)
        have hcap := up_sound (2*scale+hHi box) (2*scale+hHi box)
        rw [val_add,val_two_scale] at hcap
        have hh := pow_le_pow_left₀ (show 0≤2+a from by positivity)
          (add_le_add_right hAh 2) 2
        unfold mixedCap
        nlinarith only [hstep,hcap,hh]
      have hS : a*(2-a)^2≤val (mixedSecond box) := by
        have ha1 := hn.power_four_le_one
        have hlo : hLo box≤scale := Nat.cast_le.mp ((div_le_div_iff_of_pos_right scale_pos_real).mp
          (hAl.trans (ha1.trans_eq val_scale.symm)))
        have hδ : val (2*scale-hLo box)=2-val (hLo box) := by rw [val_sub (by omega),val_two_scale]
        have hd := up_sound (2*scale-hLo box) (2*scale-hLo box)
        rw [hδ] at hd
        have hs := pow_le_pow_left₀ (show 0≤2-a by linarith)
          (sub_le_sub_left (show val (hLo box)≤a from hAl) 2) 2
        exact (mul_le_mul hAh (hs.trans (by linarith only [hd])) (sq_nonneg _) (val_nonneg _)).trans
          (up_sound _ _)
      have hCoef := checkedW_closed hW hA0 hA hD ha0 hS
      exact (hn.lower_mixed_sixth hsg hiso hK).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (pow_nonneg hK0.le _)) (sq_nonneg _))
    · simp only [checkW,hk,if_false] at hW
      let A := mixedTraceHi box
      let D := mixedCap box
      let C := correction D (mixedTraceLo box) (mixedSecond box)
      let B := ((27*r.W:ℕ):ℝ)/(4*A:ℕ)
      let t := K^2*L*Real.sqrt B
      obtain ⟨ht,hfinal⟩ := higher_certificate hb hW hK hu
      have hData := hW
      simp only [higherCheck,Bool.and_eq_true,decide_eq_true_eq] at hData
      obtain ⟨⟨⟨hu0,ha,hP,hk2,hk31,hnW,hdW⟩,_⟩,_⟩ := hData
      have hStep := hn.lower_mixed_sixth_of_ratios hsg hiso hK
        (a:=val A) (D:=val D) (c:=val C) (a₀:=val (mixedTraceLo box)) (a₂:=val (mixedSecond box))
        hTraceHi hTraceLo hMax hSecond (val_nonneg _) (val_correction _ _ _) hk2
        (q A D C) (q_one _ _ _) (q_pos ha hP) (fun j hj _=>q_step A D C j hj) ht hfinal
      change _≤(4/27)*val A*t^2 at hStep
      have hB : 0≤B := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      unfold t at hStep
      simp only [mul_pow,Real.sq_sqrt hB,← pow_mul,show 2*2=4 by decide] at hStep
      have hEq : (4/27)*val A*(K^4*L^2*B)=val r.W*K^4*L^2 := by
        unfold B val
        push_cast
        have haA : (A:ℝ)≠0 := Nat.cast_ne_zero.mpr ha.ne'
        field_simp [haA,scale_pos_real.ne']
      rwa [hEq] at hStep
  refine ⟨?_,hR',hW'⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hM
  rcases hM with hMR | hMplain
  · have hMR' : val r.R≤(val r.M)^2 := by
      have hh := Nat.cast_le (α:=ℝ).mpr hMR
      push_cast at hh
      unfold val
      rw [div_pow]
      apply (div_le_div_iff₀ scale_pos_real (pow_pos scale_pos_real _)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hh scale_pos_real.le]
    exact second_of_cubic hn hsg hiso hK (val_nonneg _) hMR' hR'
  · have h := val_le hMplain
    simp only [val_add,val_mul_nat,val_scale,Nat.cast_ofNat] at h
    have hCoef : lowerSecondCoefficient a v≤val r.M := by
      unfold lowerSecondCoefficient
      apply (min_le_right _ _).trans
      linarith only [h,hAh]
    exact (hn.lower_unshifted_second hsg hiso hK).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (sq_nonneg _)) hL.le)

end
end SubGaussian.UnitLower.LowerMomentCertificate
