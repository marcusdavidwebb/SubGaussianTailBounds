import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Packing integer polynomials for coefficient checks

At an integer base larger than the sum of the coefficients of a polynomial
with natural coefficients, evaluating it packs its coefficients as digits.
We keep the positive and negative parts separately. Thus a constant number
of integer operations suffices per polynomial operation, before a final
digitwise comparison. No degree or coefficient bound is assumed.
-/
open Polynomial
namespace SingularValueBounds.KL.GeneralUpper.Pack

def digitsLE (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, u, _ => u == 0
  | n+1, u, v => decide (u % b ≤ v % b) && digitsLE b n (u/b) (v/b)

private lemma eval_split (p : ℕ[X]) (b : ℕ) :
    p.eval b = p.coeff 0 + b * p.divX.eval b := by
  have h := congrArg (eval b) (X_mul_divX_add p)
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm, eq_comm] using h

private lemma next {b : ℕ} {p : ℕ[X]} (hp : p.eval 1 < b) :
    p.eval b % b = p.coeff 0 ∧ p.eval b / b = p.divX.eval b ∧ p.divX.eval 1 < b := by
  rw [eval_split p 1, one_mul] at hp
  have hc : p.coeff 0 < b := by omega
  rw [eval_split p b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt hc]
  exact ⟨rfl, by omega, by omega⟩

lemma digitsLE_sound (n : ℕ) {b : ℕ} {p q : ℕ[X]}
    (hp : p.eval 1 < b) (hq : q.eval 1 < b)
    (h : digitsLE b n (p.eval b) (q.eval b) = true) (i : ℕ) :
    p.coeff i ≤ q.coeff i := by
  induction n generalizing p q i with
  | zero =>
    simp only [digitsLE, beq_iff_eq] at h
    suffices p.coeff i = 0 by omega
    clear hq
    induction i generalizing p with
    | zero => rw [← (next hp).1, h, Nat.zero_mod]
    | succ i ih =>
      rw [← coeff_divX]
      exact ih (next hp).2.2 (by rw [← (next hp).2.1, h, Nat.zero_div])
  | succ n ih =>
    simp only [digitsLE, Bool.and_eq_true, decide_eq_true_eq, (next hp).1,
      (next hq).1, (next hp).2.1, (next hq).2.1] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [← coeff_divX, ← coeff_divX]
      exact ih (next hp).2.2 (next hq).2.2 h.2 i

structure Code where
  pos : ℕ
  neg : ℕ
  mass : ℕ

def Code.add (x y : Code) : Code := ⟨x.pos+y.pos, x.neg+y.neg, x.mass+y.mass⟩
def Code.sub (x y : Code) : Code := ⟨x.pos+y.neg, x.neg+y.pos, x.mass+y.mass⟩
def Code.mul (x y : Code) : Code :=
  ⟨x.pos*y.pos+x.neg*y.neg, x.pos*y.neg+x.neg*y.pos, x.mass*y.mass⟩
def Code.nat (n : ℕ) : Code := ⟨n, 0, n⟩
def Code.var (b : ℕ) : Code := ⟨b, 0, 1⟩

def Code.check (b n : ℕ) (x : Code) : Bool :=
  decide (x.mass < b) && digitsLE b n x.neg x.pos

instance : Add Code := ⟨Code.add⟩
instance : Sub Code := ⟨Code.sub⟩
instance : Mul Code := ⟨Code.mul⟩

def Represents (b : ℕ) (t : ℝ) (x : Code) (y : ℝ) : Prop :=
  ∃ p q : ℕ[X], p.eval b = x.pos ∧ q.eval b = x.neg ∧ p.eval 1 + q.eval 1 = x.mass ∧
    p.eval₂ (Nat.castRingHom ℝ) t - q.eval₂ (Nat.castRingHom ℝ) t = y

variable {b n : ℕ} {t : ℝ} {x y : Code} {u v : ℝ}

lemma rep_nat (k : ℕ) : Represents b t (.nat k) k := by
  exact ⟨C k, 0, by simp [Code.nat]⟩

lemma rep_var : Represents b t (.var b) t := by
  exact ⟨X, 0, by simp [Code.var]⟩

lemma Represents.add (hx : Represents b t x u) (hy : Represents b t y v) :
    Represents b t (x+y) (u+v) := by
  obtain ⟨p,q,hp,hq,hm,hu⟩ := hx
  obtain ⟨r,s,hr,hs,hn,hv⟩ := hy
  refine ⟨p+r,q+s,?_,?_,?_,?_⟩
  · simp [hp,hr]; rfl
  · simp [hq,hs]; rfl
  · change _ = x.mass+y.mass
    simp only [eval_add]; omega
  · rw [← hu, ← hv, eval₂_add, eval₂_add]; ring

lemma Represents.sub (hx : Represents b t x u) (hy : Represents b t y v) :
    Represents b t (x-y) (u-v) := by
  obtain ⟨p,q,hp,hq,hm,hu⟩ := hx
  obtain ⟨r,s,hr,hs,hn,hv⟩ := hy
  refine ⟨p+s,q+r,?_,?_,?_,?_⟩
  · simp [hp,hs]; rfl
  · simp [hq,hr]; rfl
  · change _ = x.mass+y.mass
    simp only [eval_add]; omega
  · rw [← hu, ← hv, eval₂_add, eval₂_add]; ring

lemma Represents.mul (hx : Represents b t x u) (hy : Represents b t y v) :
    Represents b t (x*y) (u*v) := by
  obtain ⟨p,q,hp,hq,hm,hu⟩ := hx
  obtain ⟨r,s,hr,hs,hn,hv⟩ := hy
  refine ⟨p*r+q*s,p*s+q*r,?_,?_,?_,?_⟩
  · simp [hp,hq,hr,hs]; rfl
  · simp [hp,hq,hr,hs]; rfl
  · change _ = x.mass*y.mass
    rw [← hm, ← hn]
    simp only [eval_add, eval_mul]; ring
  · rw [← hu, ← hv]
    simp only [eval₂_add, eval₂_mul]; ring

theorem Represents.nonneg (hx : Represents b t x u) (ht : 0 ≤ t)
    (h : x.check b n = true) : 0 ≤ u := by
  obtain ⟨p,q,hp,hq,hm,hu⟩ := hx
  simp only [Code.check, Bool.and_eq_true, decide_eq_true_eq, ← hp, ← hq, ← hm] at h
  have hle := digitsLE_sound n (p:=q) (q:=p) (b:=b) (by omega) (by omega) h.2
  let k := max p.natDegree q.natDegree + 1
  rw [← hu, sub_nonneg, eval₂_eq_sum_range' _ (show q.natDegree < k by unfold k; omega) t,
    eval₂_eq_sum_range' _ (show p.natDegree < k by unfold k; omega) t]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (hle i)) (pow_nonneg ht i)

end SingularValueBounds.KL.GeneralUpper.Pack
