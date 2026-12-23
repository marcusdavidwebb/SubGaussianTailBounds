import SingularValueBounds.UnitLower.TransformCells

/-!
# Checking the entire rectangle

The two nested partitions are independent. Binary splits cover the reciprocal
dimension and tilt. On each leaf the next displacement interval begins
exactly where the preceding one ended, including both endpoints.
-/

namespace SubGaussian.UnitLower.Check

open Q Set

/-- Unreduced fractions for the few intersection coordinates that do not
have a terminating decimal representation. -/
def fraction (n d : ℕ) : Q := ⟨n, max 1 d, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

structure Band where
  lo : Q
  hi : Q
  gamma : Q
  variance : Q

def Solved (G : Band) (ν θ z : ℝ) : Prop :=
  Survives ν θ z ∨ Passes ν θ z G.gamma.val G.variance.val

def Covered (G : Band) (B : Box) : Prop :=
  ∀ {ν θ z : ℝ}, InBox B ν θ → z ∈ Ioc G.lo.val G.hi.val → Solved G ν θ z

structure Step where
  stop : ℕ
  r : ℕ

structure Remainder where
  bounds : Witness
  ends : List ℕ

def tailTest (G : Band) (B : Box) (w : Witness) (u : Q) : List ℕ → Bool
  | [] => le G.hi u
  | v :: vs => intervalTest B w G.gamma G.variance u (point v) &&
    tailTest G B w (point v) vs

def pivotTest (G : Band) (B : Box) (u : Q) : Option Remainder → Bool
  | none => le G.hi u
  | some p => p.bounds.test B && tailTest G B p.bounds u p.ends

def leafTest (G : Band) (B : Box) (u : Q) (w : Option Remainder) : List Step → Bool
  | [] => pivotTest G B u w
  | v :: vs => detTest B u (point v.stop) (point v.r) && leafTest G B (point v.stop) w vs

/-- The upper endpoint must be reached. The lower endpoint is already
covered by the preceding band, or is zero on the first band. -/
private lemma tail_sound {G : Band} {B : Box} {ν θ z : ℝ} {u : Q} {w : Witness}
    (hB : InBox B ν θ) (hg : 0 < G.gamma.val) (hu : 0 ≤ u.val)
    (hz : z ∈ Ioc u.val G.hi.val) (hw : w.test B) (vs : List ℕ)
    (h : tailTest G B w u vs) : Solved G ν θ z := by
  induction vs generalizing u with
  | nil =>
    rw [tailTest, le_spec] at h
    exact False.elim (hz.1.not_ge (hz.2.trans h))
  | cons v vs ih =>
    rw [tailTest, Bool.and_eq_true] at h
    rcases le_or_gt z (point v).val with hv | hv
    · exact .inr (interval_sound hB hg hu ⟨hz.1.le,hv⟩ hw h.1)
    · exact ih (by rw [point_val]; positivity) ⟨hv,hz.2⟩ h.2

private lemma leaf_sound {G : Band} {B : Box} {ν θ z : ℝ} {u : Q}
    (hB : InBox B ν θ) (hg : 0 < G.gamma.val) (hu : 0 ≤ u.val)
    (hz : z ∈ Ioc u.val G.hi.val) (w : Option Remainder) (vs : List Step)
    (h : leafTest G B u w vs) : Solved G ν θ z := by
  induction vs generalizing u with
  | nil =>
    cases w with
    | none =>
      rw [leafTest, pivotTest, le_spec] at h
      exact False.elim (hz.1.not_ge (hz.2.trans h))
    | some p =>
      rw [leafTest, pivotTest, Bool.and_eq_true] at h
      exact tail_sound hB hg hu hz h.1 _ h.2
  | cons v vs ih =>
    rw [leafTest, Bool.and_eq_true] at h
    rcases le_or_gt z (point v.stop).val with hv | hv
    · exact .inl (detTest_sound hB hu ⟨hz.1.le,hv⟩ h.1)
    · exact ih (by rw [point_val]; positivity) ⟨hv,hz.2⟩ h.2

inductive Tree
  | leaf (steps : List Step) (rest : Option Remainder)
  | vertical (x : ℕ) (first second : Tree)
  | horizontal (x : ℕ) (first second : Tree)

def treeTest (G : Band) (B : Box) : Tree → Bool
  | .leaf ss w => leafTest G B G.lo w ss
  | .vertical x l r =>
    lt 0 (point x) && le (point x) B.b &&
      treeTest G {B with b := point x} l && treeTest G {B with a := point x} r
  | .horizontal x l r =>
    lt 0 (point x) && le (point x) B.T &&
      treeTest G {B with T := point x} l && treeTest G {B with t := point x} r

theorem vertical {G : Band} {B : Box} {d : Q}
    (hd : lt 0 d && le d B.b)
    (h₁ : Covered G {B with b := d}) (h₂ : Covered G {B with a := d}) :
    Covered G B := by
  intro ν θ z hB hz
  simp only [Bool.and_eq_true, le_spec, lt_spec, val0] at hd
  rcases le_total ν d.val with h | h
  · exact h₁ {hB with high := h, width := hd.2.trans hB.width} hz
  · exact h₂ {hB with lo := hd.1, low := h} hz

theorem horizontal {G : Band} {B : Box} {d : Q}
    (hd : lt 0 d && le d B.T)
    (h₁ : Covered G {B with T := d}) (h₂ : Covered G {B with t := d}) :
    Covered G B := by
  intro ν θ z hB hz
  simp only [Bool.and_eq_true, le_spec, lt_spec, val0] at hd
  rcases le_total θ d.val with h | h
  · exact h₁ {hB with right := h, top := hd.2.trans hB.top} hz
  · exact h₂ {hB with small := hd.1, left := h} hz

theorem tree_sound {G : Band} {B : Box} (tree : Tree) (h₀ : le 0 G.lo && lt 0 G.gamma)
    (h : treeTest G B tree) : Covered G B := by
  induction tree generalizing B with
  | leaf ss w =>
    intro ν θ z hB hz
    simp only [Bool.and_eq_true, le_spec, lt_spec, val0] at h₀
    exact leaf_sound hB h₀.2 h₀.1 hz w ss h
  | vertical x _ _ h₁ h₂ =>
    rw [treeTest, Bool.and_eq_true, Bool.and_eq_true] at h
    exact vertical (d := point x) h.1.1 (h₁ h.1.2) (h₂ h.2)
  | horizontal x _ _ h₁ h₂ =>
    rw [treeTest, Bool.and_eq_true, Bool.and_eq_true] at h
    exact horizontal (d := point x) h.1.1 (h₁ h.1.2) (h₂ h.2)

end SubGaussian.UnitLower.Check
