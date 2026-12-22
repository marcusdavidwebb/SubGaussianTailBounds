import SingularValueBounds.GeneralUpper.Pack
import SingularValueBounds.GeneralUpper.Frac

/-!
# Homogeneous evaluation on an interval

For nonnegative t write x = (a + b t)/(d (1+t)). The grade tracks a
common positive denominator d (1+t) to a natural power. Arithmetic on the
packed numerators therefore proves polynomial inequalities on [a/d,b/d).
-/
open Set
namespace SingularValueBounds.KL.GeneralUpper.Pack

def Code.pow (x : Code) : ℕ → Code
  | 0 => .nat 1
  | n+1 => x.pow n * x

lemma Represents.pow {b : ℕ} {t : ℝ} {x : Code} {u : ℝ}
    (hx : Represents b t x u) (n : ℕ) : Represents b t (x.pow n) (u^n) := by
  induction n with
  | zero => simpa [Code.pow] using (rep_nat (b:=b) (t:=t) 1)
  | succ n ih => rw [Code.pow, pow_succ]; exact ih.mul hx

structure Grid where
  radix : ℕ
  scale : ℕ

def Grid.w (G : Grid) := Code.nat G.scale * (Code.nat 1 + Code.var G.radix)
noncomputable def Grid.W (G : Grid) (t : ℝ) := G.scale * (1+t)

lemma rep_w (G : Grid) (t : ℝ) : Represents G.radix t G.w (G.W t) := by
  simpa [Grid.w, Grid.W] using (rep_nat (b:=G.radix) (t:=t) G.scale).mul
    ((rep_nat 1).add rep_var)

structure Gr (G : Grid) where
  raw : Code
  grade : ℕ

namespace Gr
variable {G : Grid}

def bump (x : Gr G) (k : ℕ) := x.raw * G.w.pow (k-x.grade)

instance : Add (Gr G) := ⟨fun x y =>
  let k := max x.grade y.grade
  ⟨x.bump k + y.bump k,k⟩⟩
instance : Sub (Gr G) := ⟨fun x y =>
  let k := max x.grade y.grade
  ⟨x.bump k - y.bump k,k⟩⟩
instance : Mul (Gr G) := ⟨fun x y => ⟨x.raw*y.raw,x.grade+y.grade⟩⟩

def nat (k : ℕ) : Gr G := ⟨.nat k,0⟩

def coord (a b : ℕ) : Gr G := ⟨.add (.nat a) (.mul (.nat b) (.var G.radix)),1⟩

def ofInt (v : ℤ) : Gr G :=
  let n := Code.sub (.nat v.toNat) (.nat (-v).toNat)
  ⟨n*(Code.nat 1 + Code.var G.radix),1⟩

def check (x : Gr G) := x.raw.check G.radix (x.grade+1)

def Rep (t : ℝ) (x : Gr G) (u : ℝ) := Represents G.radix t x.raw (u * G.W t ^ x.grade)

variable {t : ℝ} {x y : Gr G} {u v : ℝ}
lemma Rep.bump (hx : x.Rep t u) {k : ℕ} (hk : x.grade ≤ k) :
    Represents G.radix t (x.bump k) (u * G.W t ^ k) := by
  have h := Represents.mul hx ((rep_w G t).pow (k-x.grade))
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk] at h
  exact h

lemma Rep.add (hx : x.Rep t u) (hy : y.Rep t v) : (x+y).Rep t (u+v) := by
  unfold Rep
  rw [add_mul]
  exact (hx.bump (le_max_left x.grade y.grade)).add (hy.bump (le_max_right _ _))

lemma Rep.sub (hx : x.Rep t u) (hy : y.Rep t v) : (x-y).Rep t (u-v) := by
  unfold Rep
  rw [sub_mul]
  exact (hx.bump (le_max_left x.grade y.grade)).sub (hy.bump (le_max_right _ _))

lemma Rep.mul (hx : x.Rep t u) (hy : y.Rep t v) : (x*y).Rep t (u*v) := by
  change Represents _ _ _ (u*v*G.W t ^ (x.grade+y.grade))
  rw [pow_add, mul_mul_mul_comm]
  exact Represents.mul hx hy

lemma rep_nat (k : ℕ) : (nat (G:=G) k).Rep t k := by
  simpa only [nat, Rep, pow_zero, mul_one] using (Pack.rep_nat (b:=G.radix) (t:=t) k)

lemma rep_ofInt (hs : 0 < G.scale) (v : ℤ) :
    (ofInt (G:=G) v).Rep t ((v:ℝ)/G.scale) := by
  have h := ((Pack.rep_nat (b:=G.radix) (t:=t) v.toNat).sub (Pack.rep_nat (-v).toNat)).mul
    ((Pack.rep_nat 1).add rep_var)
  have hv : (v.toNat:ℝ)-((-v).toNat:ℝ) = v := by
    simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (Int.cast (R:=ℝ))
      (show (v.toNat:ℤ) - (-v).toNat = v by omega)
  rw [hv, Nat.cast_one] at h
  unfold Rep
  change Represents _ _ _ ((v:ℝ)/G.scale * G.W t ^ 1)
  rw [Grid.W, pow_one, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (G.scale:ℝ) ≠ 0)]
  exact h

lemma rep_coord (ht : 0 ≤ t) (hs : 0 < G.scale) (a b : ℕ) :
    (coord (G:=G) a b).Rep t ((a+b*t)/G.W t) := by
  have hw : 0 < G.W t := by unfold Grid.W; positivity
  change Represents _ _ _ ((a+b*t)/G.W t * G.W t ^ 1)
  rw [pow_one, div_mul_cancel₀ _ hw.ne']
  exact (Pack.rep_nat a).add ((Pack.rep_nat b).mul rep_var)

lemma Rep.nonneg (hx : x.Rep t u) (ht : 0 ≤ t) (hs : 0 < G.scale)
    (hc : x.check = true) : 0 ≤ u := by
  have hw : 0 < G.W t := by unfold Grid.W; positivity
  exact nonneg_of_mul_nonneg_left (Represents.nonneg hx ht hc) (pow_pos hw _)

theorem interval_chart {G : Grid} (hs : 0 < G.scale) {a b : ℕ} {x : ℝ}
    (hx : x ∈ Ico ((a:ℝ)/G.scale) ((b:ℝ)/G.scale)) :
    ∃ t : ℝ, 0 ≤ t ∧ (coord (G:=G) a b).Rep t x := by
  have hs' : (0:ℝ) < G.scale := by positivity
  let t := (x*G.scale-a)/(b-x*G.scale)
  have hl := (div_le_iff₀ hs').mp hx.1
  have hh := (lt_div_iff₀ hs').mp hx.2
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh.le)
  refine ⟨t, ht, ?_⟩
  have hw : 0 < G.W t := by unfold Grid.W; positivity
  have he : (a+b*t)/G.W t = x := by
    rw [div_eq_iff hw.ne']
    unfold Grid.W t
    field_simp [sub_pos.mpr hh]
    ring
  exact he ▸ rep_coord ht hs a b

end Gr
end SingularValueBounds.KL.GeneralUpper.Pack
