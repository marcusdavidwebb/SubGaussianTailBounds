import SingularValueBounds.GeneralUpper.MomTests

open MeasureTheory Set
open scoped Matrix BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 2000000

private lemma val_two : (2:Fr).val = 2 := by change (⟨2,1⟩:Fr).val=2; norm_num
private lemma val_five : (5:Fr).val = 5 := by change (⟨5,1⟩:Fr).val=5; norm_num

namespace MomTestRow

lemma leading_val_higher (r : MomTestRow) (h : r.j ≠ 2) :
    r.leading.val=(r.j.factorial:ℝ)*(2.47:ℝ)^(r.j-1) := by
  simp only [leading,h,if_false,Fr.val_mul,Fr.val_pow,Fr.val_nat]
  congr 1
  norm_num

lemma shapeGain_val (r : MomTestRow) : r.shapeGain.val = momentGain r.j r.etaMoment.val := by
  simp only [shapeGain,momentGain,Fr.val_add,Fr.val_sub,Fr.val_mul,Fr.val_div,Fr.val_nat,
    Fr.val_one,val_two]

lemma normalizedLogTarget {r : MomTestRow} (hj2 : 2 ≤ r.j) (hLead : r.logLeadingLo.val ≤ Real.log r.leading.val)
    {L p : ℝ} (hL : 1 ≤ L) (hp : p = Real.exp (2-2*L)) :
    2-2*L+(r.logLeadingLo.val+r.lnPower.val*Real.log (r.logArgSlope.val*L+r.logArgConstant.val)) ≤
      Real.log (momentTarget r.j L p) := by
  by_cases hj : r.j=2
  · have hlog := momentTarget_log_second hL hp r.early
    rw [show r.leading.val=1 by simp [leading,hj]] at hLead
    rw [Real.log_one] at hLead
    have he1 : r.lnPower.val=1 := by simp [lnPower,hj]
    have he2 : r.logArgSlope.val=if r.early then 2.94 else 4.94 := by
      cases h : r.early <;> norm_num [logArgSlope,hj,h]
    have he3 : r.logArgConstant.val=if r.early then 3 else 0 := by
      cases h : r.early <;> norm_num [logArgConstant,hj,h,Fr.val_nat,show (3:Fr).val=3 from
        by change (⟨3,1⟩:Fr).val=3; norm_num]
    rw [hj,he1,he2,he3,one_mul]
    linarith only [hlog,hLead]
  · have hj3 : 3 ≤ r.j := by omega
    have hlog := momentTarget_log_higher hj3 (zero_lt_one.trans_le hL) hp
    rw [leading_val_higher r hj] at hLead
    simp only [lnPower,logArgSlope,logArgConstant,hj,if_false,Fr.val_nat,Fr.val_one,Fr.val_zero,
      one_mul,add_zero]
    linarith only [hlog,hLead]

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : ι → ℝ} {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p g q : ℝ}

lemma checkMoments_sound {r : MomTestRow} (hcheck : r.checkMoments = true) (hj : 2 ≤ r.j)
    (hd : 0 ≤ r.ratio.val) (D : ShiftData μ x Y X L p g q) (hη : ∑ i,x i^4 ≤ r.etaMoment.val) :
    Integrable (fun ω => (unshiftedQuadratic x Y ω)^r.j) μ ∧
    (∫ ω, (unshiftedQuadratic x Y ω)^r.j ∂μ) ≤ r.ratio.val^r.j*momentTarget r.j L p := by
  have hL := zero_lt_one.trans_le D.hL
  have hp : 0 < p := by rw [D.hp]; positivity
  by_cases h : r.j=2
  · have he := unshifted_second D hη
    rw [h]
    simp only [momentTarget,if_pos (rfl : (2:ℕ)=2)]
    simp only [checkMoments,h,if_true,Fr.le_iff, Fr.val_pow,shapeGain_val] at hcheck
    exact ⟨he.1, he.2.trans (mul_le_mul_of_nonneg_right hcheck
      (by positivity [scale_pos hL]))⟩
  have hj3 : 3 ≤ r.j := by omega
  simp only [checkMoments,h,if_false,Bool.and_eq_true,Fr.le_iff,Fr.lt_iff,
    Fr.val_zero,Fr.val_pow,val_five,Fr.val_mul,shapeGain_val] at hcheck
  obtain ⟨⟨⟨hM,hMp⟩,hExp⟩,hPow⟩ := hcheck
  have hj1 : r.j-1+1=r.j := by omega
  have hlog := Fr.certExp_sound (by decide) hExp
  simp only [Fr.val_nat,Fr.val_mul,Fr.val_pow,Fr.val_div,val_two] at hlog
  have hMexp : 2*(2*(r.j:ℝ))^r.j*Real.exp (-(r.j:ℝ)) ≤ r.scalarBound.val := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith only [(div_le_iff₀ hMp).mp hlog]
  have he := unshifted_higher D hη (k:=r.j-1) (by omega)
    hM (by rw [Nat.cast_sub (by omega : 1≤r.j),Nat.cast_one,sub_add_cancel,hj1]; exact hMexp)
  rw [hj1] at he
  refine ⟨he.1,he.2.trans ?_⟩
  have hT :
      r.leading.val*(p*L^(r.j-1)) ≤ momentTarget r.j L p := by
    rw [leading_val_higher r h,momentTarget,if_neg h]
    have hineq := pow_le_pow_left₀ (by positivity : 0≤2.47*L) (scale_ge hL.le) (r.j-1)
    have h := mul_le_mul_of_nonneg_left hineq (show 0≤p*(r.j.factorial:ℝ) by positivity)
    rw [mul_pow] at h
    linarith only [h]
  have heq : momentGain r.j r.etaMoment.val*(p*L^(r.j-1)*r.scalarBound.val) =
      momentGain r.j r.etaMoment.val*r.scalarBound.val*(p*L^(r.j-1)) := by ring
  rw [heq]
  refine (mul_le_mul_of_nonneg_right hPow (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hT (pow_nonneg hd _)

lemma sound {r : MomTestRow} (hc : r.check = true)
    (D : ShiftData μ x Y X L p g q)
    (hlo : r.lo.val ≤ L) (hhi : r.ray = false → L ≤ r.hi.val)
    (hg0 : r.coeff.val ≤ g)
    (hxz : ∀ i, x i^2 ≤ r.z.val)
    (hη : ∑ i,x i^4 ≤ r.etaTail.val)
    (hηM : ∑ i,x i^4 ≤ r.etaMoment.val)
    (hgap : ∀ i, 0 < 1-2*r.s.val*normalizedUpperEigenvalue x i)
    (hJ : spectralLogCost r.s.val x ≤ r.spectral.val) :
    (∫ ω, X ω^r.j ∂μ) ≤ momentTarget r.j L p := by
  simp only [check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hshape,hsc⟩,hlogs⟩,hm⟩,hI⟩ := hc
  simp only [checkShape,Bool.and_eq_true,decide_eq_true_eq,Fr.le_iff,Fr.lt_iff,
    Fr.val_zero,Fr.val_one,Fr.val_mul,val_two] at hshape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hj,hv⟩,hs⟩,ht⟩,ht1⟩,hz⟩,hz1⟩,
    htz⟩,hηT⟩,hg⟩,hd⟩,hd1⟩,hlo1⟩ := hshape
  have hr := interval_sound hI hlo hhi
  have hp : 0 < p := by rw [D.hp]; positivity
  have hL := zero_lt_one.trans_le D.hL
  obtain ⟨hUi,hUb⟩ := checkMoments_sound hm hj hd.le D hηM
  let M := momentTarget r.j L p
  have hM := momentTarget_pos r.j hL hp
  let N := (r.j:ℝ)*(r.j+r.v)/r.v
  let C := ((r.j:ℝ)+r.v)/r.v
  let d := r.ratio.val
  let h := r.scale.val
  let A := r.t.val+r.etaTail.val*(-Real.log (1-2*r.t.val*r.z.val)-2*r.t.val*r.z.val)/(2*r.z.val^2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hVR : 0 ≤ (r.j:ℝ)/r.v := by positivity
  have hN0 : N = r.scaleCost.val := by
    simp only [N,scaleCost,Fr.val_mul,Fr.val_div,Fr.val_nat,orders_val]
  have hC0 : C = r.logMultiplier.val := by
    simp only [C,logMultiplier,Fr.val_div,Fr.val_nat,orders_val]
  have hscale : N*h^2 ≤ r.s.val*g*L*(1-d) := by
    simp only [checkScale,Fr.le_iff,Fr.val_mul,Fr.val_pow,Fr.val_sub,Fr.val_one] at hsc
    have hgL := mul_le_mul hg0 hlo (zero_le_one.trans hlo1) D.hg.le
    have hgl := mul_le_mul_of_nonneg_left hgL hs.le
    have hh := mul_le_mul_of_nonneg_right hgl (sub_nonneg.mpr hd1)
    rw [hN0]
    refine hsc.trans ?_
    nlinarith only [hh]
  simp only [checkLogs,Bool.and_eq_true] at hlogs
  obtain ⟨⟨⟨hlg,hlt⟩,hlF⟩,hlLead⟩ := hlogs
  have hlg' := Fr.certLog_sound (by decide) hlg
  simp only [Fr.val_sub,Fr.val_mul,Fr.val_one,val_two] at hlg'
  have hlt' := Fr.certLog_sound (by decide) hlt
  have hFld := Fr.certLog_sound (by decide) hlF
  simp only [Fr.val_div,Fr.val_nat,Fr.val_neg,Fr.val_one,one_div,Real.log_inv] at hFld
  have hF : Real.log ((r.j+r.v).factorial:ℝ) ≤ r.logFactorialHi.val :=
    (neg_le_neg_iff.mp hFld)
  have hLead := Fr.certLog_sound (by decide) hlLead
  have hlogT := normalizedLogTarget hj hLead D.hL D.hp
  have hA : A ≤ r.shiftedConstant.val := by
    unfold A shiftedConstant
    simp only [Fr.val_add,Fr.val_div,Fr.val_mul,Fr.val_pow,Fr.val_sub,Fr.val_neg,val_two]
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (neg_le_neg hlg') _) hηT
  have hT :
      Real.log ((r.j+r.v).factorial:ℝ)+A-(r.j+r.v)*Real.log r.t.val ≤
      r.logFactorialHi.val+r.shiftedConstant.val-(r.j+r.v)*r.logSlopeLo.val := by
    linarith only [hF,hA,mul_le_mul_of_nonneg_left hlt'
      (show 0 ≤ (r.j:ℝ)+r.v from by positivity)]
  have hnum :
      (r.j:ℝ)/r.v*(Real.log ((r.j+r.v).factorial:ℝ)+A-(r.j+r.v)*Real.log r.t.val)-
      C*Real.log M+r.spectral.val-r.s.val*g*L-N*(2*h-h^2/2) ≤ 0 := by
    unfold momentResidual at hr
    have hEq :
        (r.j:ℝ)/r.v*(r.logFactorialHi.val+r.shiftedConstant.val-(r.j+r.v)*r.logSlopeLo.val)-
        C*(2-2*L+(r.logLeadingLo.val+r.lnPower.val*Real.log (r.logArgSlope.val*L+r.logArgConstant.val)))+
        r.spectral.val-r.s.val*r.coeff.val*L-N*(2*h-h^2/2) =
      r.constant.val+r.linear.val*L-r.logMultiplier.val*
        (r.logLeadingLo.val+r.lnPower.val*Real.log (r.logArgSlope.val*L+r.logArgConstant.val)) := by
      rw [hC0,hN0]
      unfold constant linear h
      simp only [Fr.val_add,Fr.val_sub,Fr.val_mul,Fr.val_div,Fr.val_pow,Fr.val_nat,val_two,orders_val]
      ring
    rw [← hEq] at hr
    change _ ≤ Real.log M at hlogT
    have hTmul := mul_le_mul_of_nonneg_left hT hVR
    have hLmul := mul_le_mul_of_nonneg_left hlogT hC
    have hG := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg0 hs.le) hL.le
    linarith only [hr,hTmul,hLmul,hG]
  have ht1' : r.t.val ≤ 1/2 := by simpa using ht1
  exact moment_of_test D (by omega : 0<r.j) hv hs ht ht1' hz hz1 htz hxz hη hgap hJ
    hM hd hUi hUb hscale hnum

end MomTestRow

end
end SingularValueBounds.KL.GeneralUpper
