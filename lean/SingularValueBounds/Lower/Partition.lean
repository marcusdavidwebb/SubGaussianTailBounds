import SingularValueBounds.LowerGeometry.Spectral

/-!
# Continuous coverage of the lower spectral boxes

A strip is partitioned into 200 rows in the third power sum. Within
each row, variance intervals share endpoints and may span more than one
grid unit. A skipped interval needs an explicit contradiction with a
spectral inequality. Independent chunks compose at their shared row edge.
-/

namespace SingularValueBounds.Lower.Partition

open SubGaussian.UnitLower Set Finset

variable {α : Type*}

/-- Right endpoint in units of 1/400. A missing value denotes a proposed skip. -/
structure Cell (α : Type*) where
  stop : ℕ
  value : Option α

abbrev DataTest (α : Type*) := ℕ → ℕ → ℕ → ℕ → α → Bool
abbrev DataProp (α : Type*) := ℕ → ℕ → ℕ → ℕ → α → Prop

def skip (m0 m1 v0 : ℕ) : Bool :=
  let D := 10^10
  decide (m1^4*D^2 < (m0^2+D*v0)^3 ∨ D^2 < m0^2+2*D*v0 ∨ D^2 < m0^2+D*v0)

def testCell (test : DataTest α) (m0 m1 v0 v1 : ℕ) : Option α → Bool
  | none => skip m0 m1 v0
  | some x => test m0 m1 v0 v1 x

def testRow (test : DataTest α) (i j : ℕ) : List (Cell α) → Bool
  | [] => decide (j = 60)
  | c :: cs =>
    decide (j < c.stop ∧ c.stop ≤ 60) &&
    testCell test (i*50000000) ((i+1)*50000000) (j*25000000) (c.stop*25000000) c.value &&
    testRow test i c.stop cs

def testRows (test : DataTest α) (start : ℕ) : List (List (Cell α)) → Bool
  | [] => false
  | c :: cs => testRow test start 0 c && (cs.isEmpty || testRows test (start+1) cs)

/-- The actual moments belong to one active, checked cell. -/
def Matched (P : DataProp α) (m v : ℝ) : Prop :=
  ∃ (m0 m1 v0 v1 : ℕ) (w : α), P m0 m1 v0 v1 w ∧
    (m0:ℝ)/10^10 ≤ m ∧ m ≤ (m1:ℝ)/10^10 ∧
    (v0:ℝ)/10^10 ≤ v ∧ v ≤ (v1:ℝ)/10^10

structure Admissible (m v : ℝ) : Prop where
  lo : 0 ≤ v
  hi : v ≤ 4/27
  power : (m^2+v)^3 ≤ m^4
  trace : m^2+2*v ≤ 1

def Covers (P : DataProp α) (i j : ℕ) : Prop :=
  ∀ m v : ℝ, Admissible m v → m ∈ Icc ((i:ℝ)/200) ((j:ℝ)/200) → Matched P m v

variable {P : DataProp α} {test : DataTest α}
  {i j k : ℕ} {m v : ℝ}

theorem Covers.join (h₁ : Covers P i j) (h₂ : Covers P j k) : Covers P i k := by
  intro m v ha h
  rcases le_total m ((j:ℝ)/200) with hl | hr
  · exact h₁ m v ha ⟨h.1,hl⟩
  · exact h₂ m v ha ⟨hr,h.2⟩

private lemma no_skip (h : Admissible m v) {m0 m1 v0 : ℕ}
    (h₀ : (m0:ℝ)/10^10 ≤ m) (h₁ : m ≤ (m1:ℝ)/10^10)
    (h₂ : (v0:ℝ)/10^10 ≤ v) (hs : skip m0 m1 v0) : False := by
  have hm : 0 ≤ m := (by positivity : 0 ≤ (m0:ℝ)/10^10).trans h₀
  have hlow := pow_le_pow_left₀ (by positivity) h₀ 2
  have hhigh := pow_le_pow_left₀ hm h₁ 4
  simp only [skip,decide_eq_true_eq] at hs
  rcases hs with hs | hs | hs
  · have ht : (m1:ℝ)^4*(10^10)^2 < ((m0:ℝ)^2+10^10*v0)^3 := by exact_mod_cast hs
    have hle := (pow_le_pow_left₀ (by positivity) (add_le_add hlow h₂) 3).trans
      (h.power.trans hhigh)
    field_simp at hle
    linarith only [ht,hle]
  · have ht : ((10:ℝ)^10)^2 < (m0:ℝ)^2+2*10^10*v0 := by exact_mod_cast hs
    linarith only [ht,hlow,h₂,h.trace]
  · have ht : ((10:ℝ)^10)^2 < (m0:ℝ)^2+10^10*v0 := by exact_mod_cast hs
    linarith only [ht,hlow,h₂,h.trace,h.lo]

private lemma row_sound (hsound : ∀ m0 m1 v0 v1 w, test m0 m1 v0 v1 w = true → P m0 m1 v0 v1 w)
    (h : Admissible m v) (hm : m ∈ Icc ((i:ℝ)/200) (((i+1:ℕ):ℝ)/200))
    (cs : List (Cell α)) (hv : (j:ℝ)/400 ≤ v) (hc : testRow test i j cs) :
    Matched P m v := by
  induction cs generalizing j with
  | nil =>
    rw [testRow,decide_eq_true_eq] at hc
    rw [hc] at hv
    norm_num at hv
    linarith only [hv,h.hi]
  | cons c cs ih =>
    simp only [testRow,Bool.and_eq_true] at hc
    rcases le_total v ((c.stop:ℝ)/400) with hv' | hv'
    · have h₀ : ((i*50000000:ℕ):ℝ)/10^10 ≤ m := by push_cast; linarith [hm.1]
      have h₁ : m ≤ (((i+1)*50000000:ℕ):ℝ)/10^10 := by
        have ht := hm.2
        push_cast at ht ⊢
        linarith
      have h₂ : ((j*25000000:ℕ):ℝ)/10^10 ≤ v := by push_cast; linarith
      have h₃ : v ≤ ((c.stop*25000000:ℕ):ℝ)/10^10 := by push_cast; linarith
      have ht := hc.1.2
      cases he : c.value with
      | none =>
        rw [he,testCell] at ht
        exact (no_skip h h₀ h₁ h₂ ht).elim
      | some w =>
        rw [he,testCell] at ht
        exact ⟨_,_,_,_,w,hsound _ _ _ _ _ ht,h₀,h₁,h₂,h₃⟩
    · exact ih hv' hc.2

theorem testRows_sound (hsound : ∀ m0 m1 v0 v1 w, test m0 m1 v0 v1 w = true → P m0 m1 v0 v1 w)
    (start : ℕ) (rows : List (List (Cell α))) (h : testRows test start rows) :
    Covers P start (start+rows.length) := by
  induction rows generalizing start with
  | nil => simp [testRows] at h
  | cons c cs ih =>
    rw [testRows,Bool.and_eq_true] at h
    have h₁ : Covers P start (start+1) := by
      intro m v ha hm
      exact row_sound hsound ha hm (j := 0) c (by simpa using ha.lo) h.1
    rcases cs with _ | ⟨c',cs'⟩
    · exact h₁
    have h₂ := ih (start+1) (by simpa using h.2)
    rw [show start+(c::c'::cs').length = start+1+(c'::cs').length by simp; omega]
    exact h₁.join h₂

theorem Covers.all (hc : Covers P 0 200)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {x : ι → ℝ} (hp : Normalized x) :
    Matched P (∑ i,x i^3) ((∑ i,x i^4)-(∑ i,x i^3)^2) := by
  let m := ∑ i,x i^3
  let a := ∑ i,x i^4
  have h₁ : 0 ≤ Matrix.trace (KL.compressionMatrix x x ^ 2) :=
    ((KL.compressionMatrix_nonneg hp.pos x).pow 2).trace_nonneg
  rw [hp.compression_sq] at h₁
  have h₂ : m^2 ≤ 1 := hp.cubic_fourth_comparison.1.trans hp.power_four_le_one
  apply hc
  · refine ⟨hp.spectral_variance.1,hp.spectral_variance.2,?_,?_⟩
    · rw [add_sub_cancel]
      exact hp.cubic_fourth_comparison.2
    · linarith only [h₁]
  · norm_num
    exact ⟨hp.power_three_pos.le, le_of_sq_le_sq (by simpa using h₂) zero_le_one⟩

theorem strip_index {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ i : ℕ, i < 40 ∧ ((i*250000000:ℕ):ℝ)/10^10 ≤ u ∧
      u ≤ (((i+1)*250000000:ℕ):ℝ)/10^10 := by
  let i := min 39 ⌊40*u⌋₊
  have hi : i ≤ 39 := min_le_left _ _
  have hlow : (i:ℝ) ≤ 40*u := (Nat.cast_le.mpr (min_le_right _ _)).trans
    (Nat.floor_le (by positivity))
  have hhigh : 40*u ≤ (i:ℝ)+1 := by
    rcases le_total 39 ⌊40*u⌋₊ with h | h
    · rw [show i = 39 from min_eq_left h]
      norm_num
      linarith
    · rw [show i = _ from min_eq_right h]
      exact (Nat.lt_floor_add_one _).le
  refine ⟨i,by omega,?_ ,?_⟩ <;> push_cast <;> linarith

end SingularValueBounds.Lower.Partition
