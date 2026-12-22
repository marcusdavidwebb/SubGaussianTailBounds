import SingularValueBounds.Lower.LevelSound

/-!
# Checking a hierarchy of affine bounds

At an internal node all three coefficients are lower bounds on their
counterparts below that node. A successful test therefore covers all
its leaves. Terminal coverage also bounds the cost above the last level.
-/
namespace SingularValueBounds.Lower.Levels

def Line.below (l r : Line) : Bool :=
  decide (l.k ≤ r.k ∧ l.a ≤ r.a ∧ l.b ≤ r.b)

def Tree.bottom : Tree → Line
  | .leaf l => l
  | .fork l _ _ => l

def Tree.lines : Tree → List Line
  | .leaf l => [l]
  | .fork _ left right => left.lines ++ right.lines

def Tree.valid : Tree → Bool
  | .leaf _ => true
  | .fork l left right =>
    l.below left.bottom && l.below right.bottom && left.valid && right.valid

lemma controls_of_below {l r : Line} {x z K : ℝ} (hz : 0 ≤ z)
    (hb : l.below r = true) (hl : Controls l x z K) : Controls r x z K := by
  simp only [Line.below, decide_eq_true_eq] at hb
  intro hK
  apply (hl ((Nat.cast_le.mpr hb.1).trans_lt hK)).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb.2.1) hz)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb.2.2) scale_pos.le)

lemma Tree.below_all {t : Tree} (ht : t.valid = true) (l : Line) (hl : l ∈ t.lines) :
    t.bottom.below l = true := by
  induction t with
  | leaf v =>
    simp only [Tree.lines, List.mem_singleton] at hl
    simp [Tree.bottom, Line.below, hl]
  | fork v p q ihp ihq =>
    simp only [valid, Bool.and_eq_true] at ht
    simp only [lines, List.mem_append] at hl
    rcases hl with hl | hl
    · have h := ihp ht.1.2 hl
      simp only [bottom, Line.below] at h ht ⊢
      grind
    · have h := ihq ht.2 hl
      simp only [bottom, Line.below] at h ht ⊢
      grind

theorem check_sound {s : Box} {t : Tree} {x z K : ℝ} (hf : Fits s x z K)
    (ht : t.valid = true) (h : check s t = true) :
    ∀ l ∈ t.lines, Controls l x z K := by
  induction t with
  | leaf l =>
    simp only [Tree.lines, List.mem_singleton, forall_eq]
    exact good_sound hf h
  | fork v p q ihp ihq =>
    intro l hl
    rw [check, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hp,hq⟩
    · exact controls_of_below (hf.x0.trans hf.xz) (Tree.below_all ht l hl) (good_sound hf h)
    simp only [Tree.valid, Bool.and_eq_true] at ht
    rw [Tree.lines, List.mem_append] at hl
    exact hl.elim (ihp ht.1.2 hp l) (ihq ht.2 hq l)

def sequenceCheck (step : ℕ) : ℕ → List Line → ℕ → Bool
  | base, [], top => decide (top ≤ base)
  | base, l :: ls, top => decide (l.k = base) && sequenceCheck step (base+step) ls top

/-- Integrate with a fixed continuous transition of width 10/scale. -/
def ruleCheck (base step top u : ℕ) (t : Tree) : Bool :=
  t.valid && sequenceCheck step base t.lines top &&
  decide (scale ≤ base ∧
    base * scale + step * (t.lines.map Line.a).sum ≤ 2450000 * scale ∧
    2 * step * (t.lines.map (fun l => l.b + 10)).sum ≤ (2450000+u)^2)

def batch (top : ℕ) (t : Tree) (ss : List Box) : Bool :=
  ss.all fun s => decide (s.cap ≤ top) && check s t

theorem batch_sound {top : ℕ} {t : Tree} {ss : List Box}
    (h : batch top t ss = true) (ht : t.valid = true) {s : Box} (hs : s ∈ ss)
    {x z K : ℝ} (hf : Fits s x z K) :
    K ≤ top ∧ ∀ l ∈ t.lines, Controls l x z K := by
  have hb := List.all_eq_true.mp h s hs
  rw [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨hf.cap.trans (Nat.cast_le.mpr hb.1), check_sound hf ht hb.2⟩

theorem level_bound {x z K : ℝ} {step base top : ℕ} {ls : List Line}
    (hs : sequenceCheck step base ls top = true) (ht : K ≤ top)
    (hc : ∀ l ∈ ls, Controls l x z K)
    (w : Line → ℝ) (h0 : ∀ l, 0 ≤ w l)
    (h1 : ∀ l, scale*x ≤ l.a*z + l.b*(scale:ℝ) → 1 ≤ w l) :
    K ≤ (base:ℝ) + step * (ls.map w).sum := by
  induction ls generalizing base with
  | nil =>
    simp only [sequenceCheck, decide_eq_true_eq] at hs
    simpa using ht.trans (Nat.cast_le.mpr hs)
  | cons l ls ih =>
    simp only [sequenceCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hn : 0 ≤ (ls.map w).sum := List.sum_nonneg (by
      intro t ht
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp ht
      exact h0 l)
    rw [List.map_cons, List.sum_cons]
    rcases le_or_gt K (base:ℝ) with h | h
    · exact le_trans h (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (h0 l) hn)))
    have ha := h1 l (hc l List.mem_cons_self (by rwa [hs.1]))
    have hb := ih hs.2 (fun v hv => hc v (List.mem_cons_of_mem _ hv))
    rw [Nat.cast_add] at hb
    linarith only [hb, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) step)]

end SingularValueBounds.Lower.Levels
