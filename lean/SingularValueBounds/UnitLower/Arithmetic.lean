import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the two-variable comparison

Fractions need not be reduced. This avoids taking a gcd at every node
of a small expression evaluated by the kernel. The logarithm test uses
a supplied rational upper bound, certified by a Taylor polynomial.
-/

namespace SubGaussian.UnitLower.Check

structure Q where
  num : ℤ
  den : ℕ
  pos : 0 < den

namespace Q

instance (n : ℕ) : OfNat Q n := ⟨⟨n, 1, Nat.zero_lt_one⟩⟩
instance : Add Q := ⟨fun a b => ⟨a.num*b.den+b.num*a.den, a.den*b.den,
  Nat.mul_pos a.pos b.pos⟩⟩
instance : Sub Q := ⟨fun a b => ⟨a.num*b.den-b.num*a.den, a.den*b.den,
  Nat.mul_pos a.pos b.pos⟩⟩
instance : Mul Q := ⟨fun a b => ⟨a.num*b.num, a.den*b.den, Nat.mul_pos a.pos b.pos⟩⟩

instance : Inv Q := ⟨fun a =>
  if h : a.num = 0 then 0
  else ⟨if a.num < 0 then -(a.den : ℤ) else a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩⟩

instance : Div Q := ⟨fun a b => a*b⁻¹⟩
instance : Pow Q ℕ := ⟨fun a n => ⟨a.num^n, a.den^n, Nat.pow_pos a.pos⟩⟩

def le (a b : Q) : Bool := decide (a.num*b.den ≤ b.num*a.den)
def lt (a b : Q) : Bool := decide (a.num*b.den < b.num*a.den)
def small (a b : Q) : Q := if le a b then a else b
def big (a b : Q) : Q := if le a b then b else a

noncomputable def val (a : Q) : ℝ := a.num/a.den

@[simp] lemma val_lit (n : ℕ) : val (OfNat.ofNat n) = (n : ℝ) := by
  change (↑(↑n : ℤ) : ℝ)/↑(1 : ℕ) = _
  simp

@[simp] lemma val_add (a b : Q) : val (a+b) = val a+val b := by
  have ha := a.pos
  have hb := b.pos
  change (↑(a.num*b.den+b.num*a.den : ℤ) : ℝ)/↑(a.den*b.den) = a.num/(a.den:ℝ)+b.num/(b.den:ℝ)
  push_cast
  field_simp

@[simp] lemma val_sub (a b : Q) : val (a-b) = val a-val b := by
  have ha := a.pos
  have hb := b.pos
  change (↑(a.num*b.den-b.num*a.den : ℤ) : ℝ)/↑(a.den*b.den) = a.num/(a.den:ℝ)-b.num/(b.den:ℝ)
  push_cast
  field_simp

@[simp] lemma val_mul (a b : Q) : val (a*b) = val a*val b := by
  change (↑(a.num*b.num : ℤ) : ℝ)/↑(a.den*b.den) = a.num/(a.den:ℝ)*(b.num/(b.den:ℝ))
  push_cast
  rw [div_mul_div_comm]

@[simp] lemma val_inv (a : Q) : val a⁻¹ = (val a)⁻¹ := by
  change val (if h : a.num = 0 then 0 else
    ⟨if a.num < 0 then -(a.den : ℤ) else a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩) = _
  split
  · rename_i h
    rw [val_lit]
    simp [val, h]
  rename_i h
  by_cases hn : a.num < 0
  · simp [val, hn, abs_of_neg (show (a.num:ℝ)<0 by exact_mod_cast hn)]
  · simp [val, hn, abs_of_nonneg (show 0 ≤ (a.num:ℝ) by exact_mod_cast le_of_not_gt hn)]

@[simp] lemma val_div (a b : Q) : val (a/b) = val a/val b := by
  change val (a*b⁻¹) = _
  rw [val_mul, val_inv, div_eq_mul_inv]

@[simp] lemma val_pow (a : Q) (n : ℕ) : val (a^n) = val a^n := by
  change (↑(a.num^n : ℤ) : ℝ)/↑(a.den^n) = (a.num/(a.den:ℝ))^n
  simp [div_pow]

@[simp] lemma le_spec (a b : Q) : le a b = true ↔ val a ≤ val b := by
  have ha := a.pos
  have hb := b.pos
  unfold le val
  rw [decide_eq_true_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

@[simp] lemma lt_spec (a b : Q) : lt a b = true ↔ val a < val b := by
  have ha := a.pos
  have hb := b.pos
  unfold lt val
  rw [decide_eq_true_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

@[simp] lemma small_spec (a b : Q) : val (small a b) = min (val a) (val b) := by
  unfold small
  split
  · exact (min_eq_left ((le_spec _ _).mp ‹_›)).symm
  · exact (min_eq_right (le_of_not_ge (mt (le_spec _ _).mpr ‹_›))).symm

@[simp] lemma big_spec (a b : Q) : val (big a b) = max (val a) (val b) := by
  unfold big
  split
  · exact (max_eq_right ((le_spec _ _).mp ‹_›)).symm
  · exact (max_eq_left (le_of_not_ge (mt (le_spec _ _).mpr ‹_›))).symm

@[simp] lemma val0 : val 0 = 0 := by simpa using val_lit 0
@[simp] lemma val1 : val 1 = 1 := by simpa using val_lit 1
@[simp] lemma val2 : val 2 = 2 := by simpa using val_lit 2
@[simp] lemma val3 : val 3 = 3 := by simpa using val_lit 3
@[simp] lemma val4 : val 4 = 4 := by simpa using val_lit 4
@[simp] lemma val5 : val 5 = 5 := by simpa using val_lit 5
@[simp] lemma val6 : val 6 = 6 := by simpa using val_lit 6
@[simp] lemma val7 : val 7 = 7 := by simpa using val_lit 7
@[simp] lemma val8 : val 8 = 8 := by simpa using val_lit 8
@[simp] lemma val10 : val 10 = 10 := by simpa using val_lit 10
@[simp] lemma val12 : val 12 = 12 := by simpa using val_lit 12
@[simp] lemma val16 : val 16 = 16 := by simpa using val_lit 16
@[simp] lemma val20 : val 20 = 20 := by simpa using val_lit 20
@[simp] lemma val100 : val 100 = 100 := by simpa using val_lit 100
@[simp] lemma val600 : val 600 = 600 := by simpa using val_lit 600
@[simp] lemma val1000 : val 1000 = 1000 := by simpa using val_lit 1000
@[simp] lemma val10000 : val 10000 = 10000 := by simpa using val_lit 10000
@[simp] lemma val100000 : val 100000 = 100000 := by simpa using val_lit 100000

end Q

open Q

/-- Decode a nonnegative decimal witness. -/
def point (n : ℕ) : Q := ⟨n, 10^9, by decide⟩

@[simp] lemma point_val (n : ℕ) : (point n).val = (n:ℝ)/10^9 := by norm_num [point,val]

private def taylor (x : Q) : Q :=
  1+x*(1+x/2*(1+x/3*(1+x/4*(1+x/5*(1+x/6*(1+x/7*(1+x/8)))))))

def logCheck (x y : Q) : Bool := le 0 y && le x ((taylor (y/16))^16)

private lemma taylor_le (x : Q) (hx : 0 ≤ x.val) : (taylor x).val ≤ Real.exp x.val := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg hx 9)
  unfold taylor
  norm_num [Finset.sum_range_succ, Nat.factorial]
  exact le_of_eq (by ring)

lemma logCheck_sound {x y : Q} (hx : 0 < x.val) (h : logCheck x y) :
    Real.log x.val ≤ y.val := by
  simp only [logCheck, Bool.and_eq_true, le_spec, val_pow, val0] at h
  rw [Real.log_le_iff_le_exp hx]
  have hy : 0 ≤ (y/16 : Q).val := by rw [val_div, val16]; exact div_nonneg h.1 (by norm_num)
  have hp : 0 ≤ (taylor (y/16)).val := by
    generalize y/16 = t at hy ⊢
    unfold taylor
    norm_num
    positivity
  refine h.2.trans ((pow_le_pow_left₀ hp (taylor_le _ hy) 16).trans_eq ?_)
  rw [← Real.exp_nat_mul]
  norm_num
  ring

end SubGaussian.UnitLower.Check
