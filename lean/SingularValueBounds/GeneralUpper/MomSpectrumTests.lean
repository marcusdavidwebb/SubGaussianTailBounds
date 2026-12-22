import SingularValueBounds.GeneralUpper.MomDeterminants
import SingularValueBounds.GeneralUpper.MomChecks

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1400000

private lemma val_two : (2:Fr).val = 2 := by change (⟨2,1⟩:Fr).val=2; norm_num
private lemma val_three : (3:Fr).val = 3 := by change (⟨3,1⟩:Fr).val=3; norm_num
private lemma val_six : (6:Fr).val = 6 := by change (⟨6,1⟩:Fr).val=6; norm_num
attribute [local simp] val_two val_three val_six

namespace MomentCell

def den (d s : Fr) := 1-2*s*d

def ratioBound (c : MomentCell) (a : Fr) : Fr :=
  (-c.highLogGapLo-2*c.test.s*c.opCap)/(-c.baseLogGapHi-2*a*c.opCap)

def checkOperator (c : MomentCell) (mu : Fr) :=
  (⟨223,500⟩:Fr).le c.opCap ||
    ((0:Fr).le c.opRoot &&
      (0:Fr).le (6*c.opRoot^2-2*mu*c.opRoot-1) &&
      (c.opRoot*(2+mu*c.opRoot)/3).le c.opCap)

def checkTransfer (c : MomentCell) (mu a J : Fr) :=
  (c.test.s.same a && J.le c.test.spectral) ||
    (a.le c.test.s && (0:Fr).lt c.opCap && (2*c.test.s*c.opCap).lt 1 &&
     c.checkOperator mu &&
     (0:Fr).lt (-c.baseLogGapHi-2*a*c.opCap) &&
     Fr.certLog 128 (den c.opCap c.test.s) c.highLogGapLo &&
     Fr.certLog 128 (1/den c.opCap a) (-c.baseLogGapHi) &&
     (0:Fr).le (J+a*mu) &&
     (c.ratioBound a*(J+a*mu)-c.test.s*mu).le c.test.spectral)

def highRadius (k : Fr) : Fr := if (⟨98,100⟩:Fr).le k then ⟨1,5⟩ else ⟨313,1000⟩

def checkHigh (c : MomentCell) (k : Fr) :=
  let r := highRadius k
  let d := c.opCap
  let s := c.test.s
  (0:Fr).lt s && (0:Fr).lt d && (2*s*d).lt 1 &&
  (0:Fr).le k && (0:Fr).le r && (1-k^2).le (r^2) &&
  (1+2*k-6*k^2).le 0 && (⟨1,6⟩:Fr).le k && (6*r^2).le 1 &&
  (k+k^2-2*k^3).le d && (r+r^2-2*r^3).le d &&
  Fr.certLog 128 (den d s) c.highLogGapLo &&
  (-s*k^3+(1-k^4)*((-c.highLogGapLo-2*s*d)/(2*d^2))).le c.test.spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma checkOperator_sound {c : MomentCell} {mu : Fr} (hc : c.checkOperator mu = true)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i,x i^2=1)
    (hm : normalizedUpperMean x ≤ mu.val) :
    ∀ i, normalizedUpperEigenvalue x i≤c.opCap.val := by
  simp only [checkOperator,Bool.or_eq_true,Bool.and_eq_true,Fr.le_iff,Fr.val_zero,
    Fr.val_one,Fr.val_sub,Fr.val_mul,Fr.val_pow,Fr.val_add,Fr.val_div,val_two,val_three,val_six] at hc
  rcases hc with h | ⟨⟨hr0,hr⟩,hd⟩
  · have h' : (⟨223,500⟩:Fr).val = (223:ℝ)/500 := by norm_num
    rw [h'] at h
    exact fun i => (normalized_upper_eigenvalue_lt hx h2 i).le.trans h
  · exact comparison_eigenvalue_cap hx ((normalized_upper_mean_bounds hx h2).1.trans hm)
      hm hr0 hr hd

lemma checkTransfer_sound {c : MomentCell} {mu a J : Fr} (hc : c.checkTransfer mu a J = true)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i,x i^2=1)
    (ha : 0 < a.val) (hm : normalizedUpperMean x ≤ mu.val)
    (hGap : ∀ i, 0 < 1-2*a.val*normalizedUpperEigenvalue x i)
    (hJ : spectralLogCost a.val x≤J.val) :
    (∀ i, 0 < 1-2*c.test.s.val*normalizedUpperEigenvalue x i) ∧
      spectralLogCost c.test.s.val x≤c.test.spectral.val := by
  simp only [checkTransfer,Bool.or_eq_true,Bool.and_eq_true,Fr.le_iff,Fr.lt_iff,Fr.same_iff,
    Fr.val_zero,Fr.val_one,Fr.val_mul,Fr.val_sub,Fr.val_neg,Fr.val_add,val_two] at hc
  rcases hc with ⟨hS,hJ'⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨has,hd⟩,hds⟩,hOp⟩,hR0⟩,hHigh⟩,
    hLow⟩,hJmu⟩,hResult⟩
  · rw [hS]
    exact ⟨hGap,hJ.trans hJ'⟩
  have hUpper := Fr.certLog_sound (by decide) hHigh
  simp only [den,Fr.val_sub,Fr.val_one,Fr.val_mul,val_two] at hUpper
  have hLower := Fr.certLog_sound (by decide) hLow
  simp only [den,Fr.val_sub,Fr.val_one,Fr.val_mul,Fr.val_div,Fr.val_neg,
    val_two,one_div,Real.log_inv] at hLower
  have hU : entropyRemainder c.test.s.val c.opCap.val ≤
      -c.highLogGapLo.val-2*c.test.s.val*c.opCap.val := by
    unfold entropyRemainder
    linarith only [hUpper]
  have hL : -c.baseLogGapHi.val-2*a.val*c.opCap.val ≤ entropyRemainder a.val c.opCap.val := by
    unfold entropyRemainder
    linarith only [hLower]
  have hpos : 0 < 1-2*c.test.s.val*c.opCap.val := sub_pos.mpr hds
  have hR : entropyRemainder c.test.s.val c.opCap.val /
      entropyRemainder a.val c.opCap.val ≤ (c.ratioBound a).val := by
    unfold ratioBound
    simp only [Fr.val_div,Fr.val_sub,Fr.val_mul,Fr.val_neg,val_two]
    exact (div_le_div_of_nonneg_right hU (hR0.trans_le hL).le).trans
      (div_le_div_of_nonneg_left ((entropyRemainder_nonneg hpos).trans hU) hR0 hL)
  obtain ⟨hg,hb⟩ := spectralLogCost_transfer hx h2 ha has hd hds
    (checkOperator_sound hOp hx h2 hm) hm hJ hR hJmu
  exact ⟨hg,hb.trans hResult⟩

lemma checkHigh_sound {c : MomentCell} {k : Fr} (hc : c.checkHigh k = true)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i,x i^2=1) {top : ι}
    (hk : k.val≤x top) :
    (∀ i, 0 < 1-2*c.test.s.val*normalizedUpperEigenvalue x i) ∧
      spectralLogCost c.test.s.val x≤c.test.spectral.val := by
  simp only [checkHigh,Bool.and_eq_true,Fr.lt_iff,Fr.le_iff,Fr.val_zero,Fr.val_one,
    Fr.val_mul,Fr.val_pow,Fr.val_add,Fr.val_sub,Fr.val_div,Fr.val_neg,val_two,val_six] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,hd⟩,hds⟩,hk0⟩,hr⟩,hr2⟩,hkCrit⟩,hk6⟩,hrCrit⟩,
    hkCap⟩,hrCap⟩,hl⟩,hJ⟩ := hc
  have hlo := Fr.certLog_sound (by decide) hl
  simp only [den,Fr.val_sub,Fr.val_one,Fr.val_mul,val_two] at hlo
  have hU : entropyRemainder c.test.s.val c.opCap.val/(2*c.opCap.val^2) ≤
      (-c.highLogGapLo.val-2*c.test.s.val*c.opCap.val)/(2*c.opCap.val^2) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold entropyRemainder
    linarith only [hlo]
  have hk6' : 1/6≤k.val := by simpa using hk6
  obtain ⟨hgap,hbound⟩ := spectralLogCost_high hx h2 hs hd hds hk0 hk
    (high_operator_cap hx h2 hk0 hk hr hr2 hkCrit hk6' hrCrit hkCap hrCap) hU
  exact ⟨hgap,hbound.trans hJ⟩

end MomentCell

end
end SingularValueBounds.KL.GeneralUpper
