import SingularValueBounds.GeneralUpper.MomIntervals
import SingularValueBounds.GeneralUpper.Frac

open MeasureTheory Set
open scoped Matrix BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1600000

structure MomTestRow where
  j : ℕ
  v : ℕ
  s : Fr
  t : Fr
  z : Fr
  etaTail : Fr
  etaMoment : Fr
  coeff : Fr
  spectral : Fr
  ratio : Fr
  scalarBound : Fr
  scale : Fr
  lo : Fr
  hi : Fr
  ray : Bool
  early : Bool
  logGapLo : Fr
  logSlopeLo : Fr
  logFactorialHi : Fr
  logLeadingLo : Fr
  logLeftLo : Fr
  logRightLo : Fr

namespace MomTestRow

def orders (r : MomTestRow) : Fr := Fr.nat (r.j+r.v)
def lnPower (r : MomTestRow) : Fr := if r.j=2 then 1 else Fr.nat (r.j-1)
def logArgSlope (r : MomTestRow) : Fr :=
  if r.j=2 then if r.early then ⟨294,100⟩ else ⟨494,100⟩ else 1
def logArgConstant (r : MomTestRow) : Fr :=
  if r.j=2 then if r.early then 3 else 0 else 0
def leading (r : MomTestRow) : Fr :=
  if r.j=2 then 1 else Fr.nat r.j.factorial*(⟨247,100⟩:Fr)^(r.j-1)
def scaleCost (r : MomTestRow) : Fr := Fr.nat r.j * r.orders / Fr.nat r.v
def logMultiplier (r : MomTestRow) : Fr := r.orders / Fr.nat r.v
def shiftedConstant (r : MomTestRow) : Fr :=
  r.t+r.etaTail*(-r.logGapLo-2*r.t*r.z)/(2*r.z^2)
def constant (r : MomTestRow) : Fr :=
  (Fr.nat r.j / Fr.nat r.v)*(r.logFactorialHi+r.shiftedConstant-r.orders*r.logSlopeLo)
    +r.spectral-r.scaleCost*(2*r.scale-r.scale^2/2)-2*r.logMultiplier
def linear (r : MomTestRow) : Fr := 2*r.logMultiplier-r.s*r.coeff
def shapeGain (r : MomTestRow) : Fr :=
  (1+(2*Fr.nat r.j-2)*r.etaMoment)/(2*Fr.nat r.j-1)

def checkEndpoint (r : MomTestRow) (L witness : Fr) : Bool :=
  (0:Fr).lt (r.logArgSlope*L+r.logArgConstant) &&
  Fr.certLog 128 (r.logArgSlope*L+r.logArgConstant) witness &&
  (r.constant+r.linear*L-r.logMultiplier*(r.logLeadingLo+r.lnPower*witness)).le 0

def checkShape (r : MomTestRow) : Bool :=
  decide (2 ≤ r.j ∧ 0 < r.v) &&
  (0:Fr).lt r.s && (0:Fr).lt r.t && r.t.le ⟨1,2⟩ &&
  (0:Fr).lt r.z && r.z.le 1 && (2*r.t*r.z).lt 1 &&
  (0:Fr).le r.etaTail && (0:Fr).lt r.coeff &&
  (0:Fr).lt r.ratio && r.ratio.le 1 && (1:Fr).le r.lo

def checkScale (r : MomTestRow) : Bool :=
  (r.scaleCost*r.scale^2).le (r.s*r.coeff*r.lo*(1-r.ratio))

def checkLogs (r : MomTestRow) : Bool :=
  Fr.certLog 128 (1-2*r.t*r.z) r.logGapLo &&
  Fr.certLog 128 r.t r.logSlopeLo &&
  Fr.certLog 128 (1/Fr.nat (r.j+r.v).factorial) (-r.logFactorialHi) &&
  Fr.certLog 128 r.leading r.logLeadingLo

def checkMoments (r : MomTestRow) : Bool :=
  if r.j=2 then r.shapeGain.le (r.ratio^2)
  else (5^(r.j-1) : Fr).le r.scalarBound && (0:Fr).lt r.scalarBound &&
    Fr.certExp 128 (Fr.nat r.j) (2*(2*Fr.nat r.j)^r.j/r.scalarBound) &&
    (r.shapeGain*r.scalarBound).le (r.ratio^r.j*r.leading)

def checkInterval (r : MomTestRow) : Bool :=
  r.checkEndpoint r.lo r.logLeftLo &&
  (if r.ray then r.linear.le 0 else r.checkEndpoint r.hi r.logRightLo)

def check (r : MomTestRow) : Bool :=
  r.checkShape && r.checkScale && r.checkLogs && r.checkMoments && r.checkInterval

lemma orders_val (r : MomTestRow) : r.orders.val = (r.j:ℝ)+r.v := by simp [orders]
lemma leading_pos (r : MomTestRow) : 0 < r.leading.val := by
  unfold leading
  split
  · norm_num
  · rw [Fr.val_mul,Fr.val_nat,Fr.val_pow]
    have h : (⟨247,100⟩:Fr).val = (2.47:ℝ) := by norm_num
    rw [h]
    positivity
lemma lnPower_nonneg (r : MomTestRow) : 0 ≤ r.lnPower.val := by
  unfold lnPower
  split <;> simp [Fr.val_one]
lemma logArgSlope_nonneg (r : MomTestRow) : 0 ≤ r.logArgSlope.val := by
  unfold logArgSlope
  split
  · split <;> norm_num
  · norm_num
lemma logMultiplier_nonneg (r : MomTestRow) : 0 ≤ r.logMultiplier.val := by
  unfold logMultiplier orders
  simp only [Fr.val_div,Fr.val_nat]
  positivity

lemma endpoint_sound {r : MomTestRow} {L l : Fr} (hv : r.checkEndpoint L l = true) :
    0 < r.logArgSlope.val*L.val+r.logArgConstant.val ∧
    momentResidual r.constant.val r.linear.val r.logMultiplier.val r.logLeadingLo.val
      r.lnPower.val r.logArgSlope.val r.logArgConstant.val L.val ≤ 0 := by
  simp only [checkEndpoint,Bool.and_eq_true,Fr.lt_iff,Fr.le_iff,Fr.val_zero,
    Fr.val_mul,Fr.val_add,Fr.val_sub] at hv
  obtain ⟨⟨hp,hl⟩,h⟩ := hv
  have hl' := Fr.certLog_sound (by decide) hl
  rw [Fr.val_add,Fr.val_mul] at hl'
  refine ⟨hp, ?_⟩
  unfold momentResidual
  have h' := mul_le_mul_of_nonneg_left hl' (mul_nonneg r.logMultiplier_nonneg r.lnPower_nonneg)
  nlinarith only [h,h']

lemma interval_sound {r : MomTestRow} (hc : r.checkInterval = true) {L : ℝ}
    (hlo : r.lo.val ≤ L) (hhi : r.ray = false → L ≤ r.hi.val) :
    momentResidual r.constant.val r.linear.val r.logMultiplier.val r.logLeadingLo.val
      r.lnPower.val r.logArgSlope.val r.logArgConstant.val L ≤ 0 := by
  simp only [checkInterval,Bool.and_eq_true] at hc
  obtain ⟨hl,hr⟩ := hc
  have left := endpoint_sound hl
  cases h : r.ray
  · simp only [h,Bool.false_eq_true,if_false] at hr
    obtain ⟨hp,hh⟩ := endpoint_sound hr
    exact momentResidual_le_of_endpoints r.logMultiplier_nonneg r.lnPower_nonneg
      left.1 hp left.2 hh ⟨hlo,hhi h⟩
  · simp only [h, if_true, Fr.le_iff, Fr.val_zero] at hr
    exact momentResidual_le_of_ray hr r.logMultiplier_nonneg r.lnPower_nonneg
      r.logArgSlope_nonneg left.1 left.2 hlo

end MomTestRow

structure MomentCell where
  test : MomTestRow
  opCap : Fr
  opRoot : Fr
  highLogGapLo : Fr
  baseLogGapHi : Fr

structure MomentBlock where
  massCap : Fr
  coeff : Fr
  lo : Fr
  hi : Fr
  kind : ℕ
  index : ℕ
  cells : List MomentCell

end
end SingularValueBounds.KL.GeneralUpper
