import SingularValueBounds.GeneralUpper.Pade

/-!
# Unreduced rational arithmetic for finite certificates
-/
namespace SingularValueBounds.KL.GeneralUpper

structure Fr where
  num : ℤ
  den : ℕ

namespace Fr

def d (x : Fr) : ℕ := max x.den 1
noncomputable def val (x : Fr) : ℝ := x.num / (x.d:ℝ)
def nat (x : ℕ) : Fr := ⟨x,1⟩
instance (n : ℕ) : OfNat Fr n := ⟨nat n⟩
instance : Add Fr := ⟨fun x y => ⟨x.num*y.d+y.num*x.d,x.d*y.d⟩⟩
instance : Neg Fr := ⟨fun x => ⟨-x.num,x.d⟩⟩
instance : Sub Fr := ⟨fun x y => x + -y⟩
instance : Mul Fr := ⟨fun x y => ⟨x.num*y.num,x.d*y.d⟩⟩
instance : Div Fr := ⟨fun x y => ⟨x.num*(y.d:ℤ)*y.num.sign,x.d*y.num.natAbs⟩⟩
instance : Pow Fr ℕ := ⟨fun x n => ⟨x.num^n,x.d^n⟩⟩

def le (x y : Fr) := decide (x.num*y.d ≤ y.num*x.d)
def lt (x y : Fr) := decide (x.num*y.d < y.num*x.d)

theorem d_pos (x : Fr) : 0 < x.d := lt_of_lt_of_le (by decide) (le_max_right _ _)
theorem d_pos_real (x : Fr) : 0 < (x.d:ℝ) := Nat.cast_pos.mpr x.d_pos

@[simp] lemma val_mk (n : ℤ) {m : ℕ} (hm : 0 < m) :
    val ⟨n,m⟩ = (n:ℝ)/m := by
  simp only [val, d, max_eq_left (show 1 ≤ m by omega)]

@[simp] lemma val_nat (n : ℕ) : (nat n).val = n := by simp [nat]

@[simp] lemma val_ofNat (n : ℕ) : (OfNat.ofNat n : Fr).val = (n:ℝ) :=
  val_nat n

@[simp] lemma val_add (x y : Fr) : (x+y).val = x.val+y.val := by
  change val ⟨_,_⟩ = _
  rw [val_mk _ (Nat.mul_pos x.d_pos y.d_pos)]
  unfold val
  push_cast
  have := x.d_pos_real
  have := y.d_pos_real
  field_simp

@[simp] lemma val_neg (x : Fr) : (-x).val = -x.val := by
  change val ⟨_,_⟩ = _
  rw [val_mk _ x.d_pos]
  simp [val, neg_div]

@[simp] lemma val_sub (x y : Fr) : (x-y).val = x.val-y.val := by
  change (x + -y).val = _
  simp [sub_eq_add_neg]

@[simp] lemma val_mul (x y : Fr) : (x*y).val = x.val*y.val := by
  change val ⟨_,_⟩ = _
  rw [val_mk _ (Nat.mul_pos x.d_pos y.d_pos)]
  unfold val
  push_cast
  ring

@[simp] lemma val_div (x y : Fr) : (x/y).val = x.val/y.val := by
  change val ⟨_,_⟩ = _
  rcases lt_trichotomy y.num 0 with h|h|h
  · rw [val_mk _ (Nat.mul_pos x.d_pos (Int.natAbs_pos.mpr h.ne))]
    have he : (y.num.natAbs:ℝ) = -(y.num:ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast (R:=ℝ)) (show (y.num.natAbs:ℤ) = -y.num by omega)
    rw [Int.sign_eq_neg_one_of_neg h]
    unfold val
    push_cast
    rw [he, div_div_eq_mul_div]
    ring
  · simp [val,h]
  · rw [val_mk _ (Nat.mul_pos x.d_pos (Int.natAbs_pos.mpr h.ne'))]
    have he : (y.num.natAbs:ℝ) = (y.num:ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R:=ℝ)) (show (y.num.natAbs:ℤ) = y.num by omega)
    rw [Int.sign_eq_one_of_pos h]
    unfold val
    push_cast
    rw [he, div_div_eq_mul_div]
    ring

@[simp] lemma val_pow (x : Fr) (n : ℕ) : (x^n).val = x.val^n := by
  change val ⟨_,_⟩ = _
  rw [val_mk _ (pow_pos x.d_pos n)]
  unfold val
  push_cast
  rw [div_pow]

@[simp] lemma le_iff (x y : Fr) : x.le y = true ↔ x.val ≤ y.val := by
  rw [le, decide_eq_true_eq, val, val, div_le_div_iff₀ x.d_pos_real y.d_pos_real]
  norm_cast

@[simp] lemma lt_iff (x y : Fr) : x.lt y = true ↔ x.val < y.val := by
  rw [lt, decide_eq_true_eq, val, val, div_lt_div_iff₀ x.d_pos_real y.d_pos_real]
  norm_cast

@[simp] theorem val_zero : (0:Fr).val = 0 := by change (nat 0).val = 0; simp
@[simp] theorem val_one : (1:Fr).val = 1 := by change (nat 1).val = 1; simp

def padeNum (x : Fr) := nat 4*(nat 210+x*(nat 90+x*(nat 15+x)))
def padeDen (x : Fr) := nat 840-x*(nat 480-x*(nat 120-x*(nat 16-x)))
def expLower (n : ℕ) (x : Fr) := (padeNum (x/nat n) / padeDen (x/nat n))^n

theorem expLower_le {n : ℕ} (hn : 0 < n) {x : Fr}
    (h : le 0 (padeNum (x/nat n)) = true) :
    (expLower n x).val ≤ Real.exp x.val := by
  have hp (z : Fr) : (padeNum z).val = Pade.P z.val := by simp [padeNum, Pade.P]; ring
  have hq (z : Fr) : (padeDen z).val = Pade.Q z.val := by simp [padeDen, Pade.Q]; ring
  rw [le_iff, hp] at h
  norm_num at h
  unfold expLower
  rw [val_pow, val_div, hp, hq, val_div, val_nat, div_pow]
  convert! Pade.scaled n h using 2
  field_simp

def certExp (n : ℕ) (x a : Fr) : Bool :=
  le 0 (padeNum (x/nat n)) && a.le (expLower n x)

lemma certExp_sound {n : ℕ} (hn : 0 < n) {x a : Fr}
    (h : certExp n x a = true) : a.val ≤ Real.exp x.val := by
  rw [certExp, Bool.and_eq_true, le_iff a] at h
  exact h.2.trans (expLower_le hn h.1)

def certLog (n : ℕ) (x a : Fr) : Bool :=
  lt 0 x && certExp n (-a) (1/x)

lemma certLog_sound {n : ℕ} (hn : 0 < n) {x a : Fr}
    (h : certLog n x a = true) : a.val ≤ Real.log x.val := by
  rw [certLog, Bool.and_eq_true, lt_iff] at h
  obtain ⟨hx,he⟩ := h
  have hh := certExp_sound hn he
  norm_num [Real.exp_neg] at hh hx
  exact (Real.le_log_iff_exp_le hx).mpr ((inv_le_inv₀ hx (Real.exp_pos _)).mp hh)

end Fr
end SingularValueBounds.KL.GeneralUpper
