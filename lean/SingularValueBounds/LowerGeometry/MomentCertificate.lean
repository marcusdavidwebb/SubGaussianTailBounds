import SingularValueBounds.LowerGeometry.MomentRatioFixed

/-! The finite check for the general lower moment inputs. -/

open Finset Matrix MeasureTheory Set
open scoped BigOperators Matrix

namespace SubGaussian.UnitLower.LowerMomentCertificate

open SingularValueBounds SingularValueBounds.KL
open SingularValueBounds.KL.GaussianPower

noncomputable section

set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

structure Box where
  mLo : ℕ
  mHi : ℕ
  vLo : ℕ
  vHi : ℕ

structure Bounds where
  M : ℕ
  R : ℕ
  W : ℕ

structure Witness where
  sqrtH : ℕ
  kR : ℕ
  kW : ℕ

def hLo (b : Box) := down b.mLo b.mLo+b.vLo
def hHi (b : Box) := min scale (up b.mHi b.mHi+b.vHi)
def mixedTraceHi (b : Box) := 2*scale-hLo b-b.vLo
def mixedTraceLo (b : Box) := max scale (2*scale-hHi b-b.vHi)
def mixedCap (b : Box) := ceilDiv (up (2*scale+hHi b) (2*scale+hHi b)) 8
def mixedSecond (b : Box) := up (hHi b) (up (2*scale-hLo b) (2*scale-hLo b))
def correction (D a₀ a₂ : ℕ) := down D a₀-a₂
def sixthCap (b : Box) (w : Witness) :=
  min (up (hHi b) w.sqrtH) (up (hHi b) (hHi b)+2*b.vHi)
def mixedCube (a : ℕ) := up a (up a a)

def checkR (band : ExpBand) (box : Box) (r : Bounds) (w : Witness) : Bool :=
  if w.kR=0 then decide (5*(scale+6*hHi box+8*sixthCap box w)≤3*r.R)
  else higherCheck band scale w.sqrtH (correction w.sqrtH scale (hHi box)) w.kR r.R scale

def checkW (band : ExpBand) (box : Box) (r : Bounds) (w : Witness) : Bool :=
  let a := mixedTraceHi box
  let D := mixedCap box
  let a₂ := mixedSecond box
  if w.kW=0 then decide (20*(mixedCube a+up (6*a+8*D) a₂)≤81*r.W)
  else higherCheck band a D (correction D (mixedTraceLo box) a₂) w.kW (27*r.W) (4*a)

def check (band : ExpBand) (box : Box) (r : Bounds) (w : Witness) : Bool :=
  decide (hHi box * scale≤w.sqrtH^2) &&
  (decide (r.R*scale≤r.M^2) || decide (5*(scale+2*hHi box)≤3*r.M)) &&
  checkR band box r w && checkW band box r w

lemma val_sub_max (a b : ℕ) : val (a-b)=max 0 (val a-val b) := by
  by_cases h : b≤a
  · rw [val_sub h,max_eq_right (sub_nonneg.mpr (val_le h))]
  · rw [Nat.sub_eq_zero_of_le (by omega),val_zero,max_eq_left
      (sub_nonpos.mpr (val_le (by omega)))]

lemma val_correction (D a₀ a₂ : ℕ) :
    val (correction D a₀ a₂)≤max 0 (val D*val a₀-val a₂) := by
  unfold correction
  rw [val_sub_max]
  exact max_le_max_left _ (sub_le_sub_right (down_sound _ _) _)

lemma val_two_scale : val (2*scale)=2 := by norm_num

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

omit [DecidableEq ι] in
lemma quartic_bounds (hn : Normalized p) {box : Box}
    (hm : (∑ i,p i^3)∈Icc (val box.mLo) (val box.mHi))
    (hv : (∑ i,p i^4)-(∑ i,p i^3)^2∈Icc (val box.vLo) (val box.vHi)) :
    val (hLo box)≤∑ i,p i^4 ∧ (∑ i,p i^4)≤val (hHi box) := by
  have hm0 : 0≤∑ i,p i^3 := Finset.sum_nonneg fun i _=>pow_nonneg (hn.pos i).le _
  have hmLo := pow_le_pow_left₀ (val_nonneg _) hm.1 2
  have hmHi := pow_le_pow_left₀ hm0 hm.2 2
  constructor
  · unfold hLo
    rw [val_add]
    have hh := down_sound box.mLo box.mLo
    linarith only [hh,hmLo,hv.1,pow_two (val box.mLo)]
  · unfold hHi
    have h : val (min scale (up box.mHi box.mHi+box.vHi))=
      min (val scale) (val (up box.mHi box.mHi+box.vHi)) := by
      rcases le_total scale (up box.mHi box.mHi+box.vHi) with hh|hh
      · rw [min_eq_left hh,min_eq_left (val_le hh)]
      · rw [min_eq_right hh,min_eq_right (val_le hh)]
    rw [h,val_scale,val_add]
    refine le_min hn.power_four_le_one ?_
    have hh := up_sound box.mHi box.mHi
    linarith only [hh,hmHi,hv.2,pow_two (val box.mHi)]

lemma checked_sqrt {box : Box} {w : Witness}
    (h : hHi box*scale≤w.sqrtH^2) :
    Real.sqrt (val (hHi box))≤val w.sqrtH := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (val_nonneg _)).mp
  rw [Real.sq_sqrt (val_nonneg _)]
  have hh := Nat.cast_le (α:=ℝ).mpr h
  push_cast at hh
  unfold val
  rw [div_pow]
  apply (div_le_div_iff₀ scale_pos_real (pow_pos scale_pos_real _)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hh scale_pos_real.le]

lemma mixed_trace_bounds (hn : Normalized p) {box : Box}
    (hlo : val (hLo box)≤∑ i,p i^4) (hhi : (∑ i,p i^4)≤val (hHi box))
    (hv : (∑ i,p i^4)-(∑ i,p i^3)^2∈Icc (val box.vLo) (val box.vHi)) :
    val (mixedTraceLo box)≤∑ i,lowerMixedWeight p i ∧
    (∑ i,lowerMixedWeight p i)≤val (mixedTraceHi box) := by
  have hsum1 : 1≤∑ i,lowerMixedWeight p i := by
    rw [← hn.norm]
    exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (hn.compression_sq_diagonal_nonneg i)
  rw [hn.lowerMixedWeight_sum]
  rw [hn.lowerMixedWeight_sum] at hsum1
  constructor
  · unfold mixedTraceLo
    rcases le_total scale (2*scale-hHi box-box.vHi) with hh|hh
    · have hh₁ : hHi box≤2*scale := (min_le_left _ _).trans (by omega)
      have hh₂ : box.vHi≤2*scale-hHi box :=
        (Nat.sub_pos_iff_lt.mp (scale_pos.trans_le hh)).le
      rw [max_eq_right hh,val_sub hh₂,val_sub hh₁,val_two_scale]
      linarith only [hhi,hv.2]
    · rw [max_eq_left hh,val_scale]
      exact hsum1
  · unfold mixedTraceHi
    have h1 := val_sub_lower (2*scale) (hLo box)
    have h2 := val_sub_lower (2*scale-hLo box) box.vLo
    rw [val_two_scale] at h1
    linarith only [h1,h2,hlo,hv.1]

lemma mixed_weight_caps (hn : Normalized p) {box : Box}
    (hlo : val (hLo box)≤∑ i,p i^4) (hhi : (∑ i,p i^4)≤val (hHi box)) :
    (∀ i, lowerMixedWeight p i≤val (mixedCap box)) ∧
      (∑ i,(lowerMixedWeight p i)^2)≤val (mixedSecond box) := by
  let a := ∑ i,p i^4
  have ha0 : 0≤a := Finset.sum_nonneg fun i _=>pow_nonneg (hn.pos i).le _
  have ha1 : a≤1 := hn.power_four_le_one
  have hloN : hLo box≤scale := by
    have hv := hlo.trans ha1
    rw [← val_scale] at hv
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right scale_pos_real).mp hv)
  have hstep := val_ceilDiv (n:=up (2*scale+hHi box) (2*scale+hHi box)) (by decide : 0<8)
  have hcap := up_sound (2*scale+hHi box) (2*scale+hHi box)
  rw [val_add,val_two_scale] at hcap
  have hhi' : a≤val (hHi box) := hhi
  have hh := pow_le_pow_left₀ (show 0≤2+a from by positivity)
    (add_le_add_right hhi' 2) 2
  have hcap' : (2+a)^2/8≤val (mixedCap box) := by
    unfold mixedCap
    nlinarith only [hstep,hcap,hh]
  refine ⟨fun i=>(hn.lowerMixedWeight_cap i).trans hcap',hn.lowerMixedWeight_square.trans ?_⟩
  unfold mixedSecond
  have hδ : val (2*scale-hLo box)=2-val (hLo box) := by
    rw [val_sub (by omega),val_two_scale]
  have hd := up_sound (2*scale-hLo box) (2*scale-hLo box)
  rw [hδ] at hd
  have hs := pow_le_pow_left₀ (show 0≤2-a by linarith)
    (sub_le_sub_left (show val (hLo box)≤a from hlo) 2) 2
  have hstep := up_sound (hHi box) (up (2*scale-hLo box) (2*scale-hLo box))
  exact (mul_le_mul hhi' (hs.trans (by linarith only [hd])) (sq_nonneg _)
    (val_nonneg _)).trans hstep

end
end SubGaussian.UnitLower.LowerMomentCertificate
