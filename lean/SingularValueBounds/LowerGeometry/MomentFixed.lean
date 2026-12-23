import SingularValueBounds.LowerGeometry.HigherRatio
import SingularValueBounds.GeneralUpper.Frac

/-! Fixed-point arithmetic and reusable endpoint exp bounds for lower moments. -/

open Finset
open scoped BigOperators

namespace SubGaussian.UnitLower.LowerMomentCertificate

noncomputable section

set_option maxHeartbeats 1300000

def scale : ℕ := 10000000000

def val (n : ℕ) : ℝ := (n:ℝ)/scale

lemma scale_pos : 0 < scale := by decide
lemma scale_pos_real : 0 < (scale:ℝ) := Nat.cast_pos.mpr scale_pos
lemma val_nonneg (n : ℕ) : 0 ≤ val n := div_nonneg (Nat.cast_nonneg _) scale_pos_real.le
lemma val_pos {n : ℕ} (hn : 0 < n) : 0 < val n := div_pos (Nat.cast_pos.mpr hn) scale_pos_real

lemma val_le {a b : ℕ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) scale_pos_real.le

@[simp] lemma val_scale : val scale = 1 := div_self scale_pos_real.ne'
@[simp] lemma val_zero : val 0 = 0 := by simp [val]
@[simp] lemma val_add (a b : ℕ) : val (a+b)=val a+val b := by
  unfold val
  rw [Nat.cast_add,add_div]
@[simp] lemma val_sub {a b : ℕ} (h : b≤a) : val (a-b)=val a-val b := by
  unfold val
  rw [Nat.cast_sub h,sub_div]
@[simp] lemma val_mul_nat (a b : ℕ) : val (a*b)=(a:ℝ)*val b := by
  unfold val
  rw [Nat.cast_mul,mul_div_assoc]

def ceilDiv (n d : ℕ) : ℕ := (n+d-1)/d

lemma ceilDiv_sound {n d : ℕ} (hd : 0<d) : n ≤ ceilDiv n d*d := by
  have hmod := Nat.mod_lt (n+d-1) hd
  have hrem := Nat.div_add_mod (n+d-1) d
  rw [Nat.mul_comm d] at hrem
  unfold ceilDiv
  omega

def up (a b : ℕ) : ℕ := ceilDiv (a*b) scale
def down (a b : ℕ) : ℕ := (a*b)/scale

lemma up_sound (a b : ℕ) : val a*val b ≤ val (up a b) := by
  have h := Nat.cast_le (α:=ℝ).mpr (ceilDiv_sound (n:=a*b) scale_pos)
  change ((a*b:ℕ):ℝ) ≤ ((up a b*scale:ℕ):ℝ) at h
  push_cast at h
  unfold val
  rw [div_mul_div_comm]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp [scale_pos_real.ne']

lemma down_sound (a b : ℕ) : val (down a b) ≤ val a*val b := by
  have h := Nat.cast_le (α:=ℝ).mpr (Nat.div_mul_le_self (a*b) scale)
  change ((down a b*scale:ℕ):ℝ) ≤ ((a*b:ℕ):ℝ) at h
  push_cast at h
  unfold val
  rw [div_mul_div_comm]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (by positivity))
  field_simp [scale_pos_real.ne']

lemma val_sub_lower (a b : ℕ) : val a-val b ≤ val (a-b) := by
  by_cases h : b≤a
  · rw [val_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega),val_zero]
    exact sub_nonpos.mpr (val_le (by omega))

lemma val_ceilDiv {n d : ℕ} (hd : 0<d) :
    val n/d ≤ val (ceilDiv n d) := by
  have h := Nat.cast_le (α:=ℝ).mpr (ceilDiv_sound (n:=n) hd)
  push_cast at h
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  unfold val
  rw [div_div]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp [scale_pos_real.ne',hd'.ne']

structure ExpBand where
  uLo : ℕ
  uHi : ℕ
  expLo : ℕ
  expHi : ℕ

open SingularValueBounds.KL.GeneralUpper

def frac (n : ℕ) : Fr := ⟨n,scale⟩

lemma frac_val (n : ℕ) : (frac n).val=val n := by
  rw [frac,Fr.val_mk _ scale_pos,Int.cast_natCast,val]

def ExpBand.checkPoint (u e : ℕ) : Bool :=
  decide (0<e) && Fr.certExp 128 (4-4/frac u) (1/frac e)

def ExpBand.check (b : ExpBand) : Bool :=
  decide (b.uLo≤b.uHi ∧ b.uHi≤scale) &&
  (if b.uLo=0 then true
   else checkPoint b.uLo b.expLo && checkPoint b.uHi b.expHi)

structure ExpBand.Valid (b : ExpBand) : Prop where
  hu : val b.uLo≤val b.uHi
  hu1 : val b.uHi≤1
  low : 0<b.uLo → Real.exp (4/val b.uLo-4)≤val b.expLo
  high : 0<b.uLo → Real.exp (4/val b.uHi-4)≤val b.expHi

lemma ExpBand.checkPoint_sound {u e : ℕ} (h : ExpBand.checkPoint u e=true) :
    Real.exp (4/val u-4)≤val e := by
  simp only [checkPoint,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := Fr.certExp_sound (by decide) h.2
  have h4 : (4:Fr).val = (4:ℝ) := by change (⟨4,1⟩:Fr).val=4; norm_num
  simp only [Fr.val_div,Fr.val_sub,h4,Fr.val_one,frac_val] at hh
  rw [show 4-4/val u = -(4/val u-4) by ring,Real.exp_neg] at hh
  exact (inv_le_inv₀ (val_pos h.1) (Real.exp_pos _)).mp (by simpa only [one_div] using hh)

theorem ExpBand.sound {b : ExpBand} (h : b.check=true) : b.Valid := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨horder,hmax⟩,hpts⟩ := h
  refine ⟨val_le horder, (val_le hmax).trans_eq val_scale,?_ ,?_⟩
  all_goals
    intro hp
    simp only [if_neg hp.ne',Bool.and_eq_true] at hpts
  · exact checkPoint_sound hpts.1
  · exact checkPoint_sound hpts.2

end
end SubGaussian.UnitLower.LowerMomentCertificate
