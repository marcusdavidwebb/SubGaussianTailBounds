import SingularValueBounds.GeneralUpper.CurveEndpoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Interval certificates for spectral scores

Each segment carries a one-sided bound on the derivative and two
logarithm witnesses at an endpoint. The second logarithm can be omitted
when its multiplier is zero.
-/
open Real Set
namespace SingularValueBounds.KL.GeneralUpper.Curve
open Pack

def ValidAt (p : Curve ℝ) (x : ℝ) :=
  0 < p.D x ∧ 0 < p.R x ∧ 0 < p.N x ∧ 0 ≤ p.score x

private lemma from_slope (p : Curve ℝ) {a b m v : ℝ} (up : Bool)
    (hg : ∀ x ∈ Icc a b, 0 < p.D x ∧ 0 < p.R x ∧ 0 < p.N x)
    (h : ∀ x ∈ Ioo a b, if up then 0 ≤ p.numerator x m else p.numerator x m ≤ 0)
    (hv : v ≤ p.score (if up then a else b))
    (h0 : 0 ≤ v) (h1 : 0 ≤ v + m*((if up then b else a)-(if up then a else b)))
    {x : ℝ} (hx : x ∈ Icc a b) : 0 ≤ p.score x := by
  let f := fun y => p.score y - m*y
  have hd (y : ℝ) (hy : y ∈ Icc a b) : HasDerivAt f (p.slope y-m) y := by
    obtain ⟨hD,hR,hN⟩ := hg y hy
    simpa only [mul_one] using!
      (deriv_score hD hR hN).sub ((hasDerivAt_id' y).const_mul m)
  have hc : ContinuousOn f (Icc a b) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hd' (y : ℝ) (hy : y ∈ interior (Icc a b)) :=
    (hd y (interior_subset hy)).hasDerivWithinAt (s := interior (Icc a b))
  have hs (y : ℝ) (hy : y ∈ interior (Icc a b)) :
      if up then 0 ≤ p.slope y-m else p.slope y-m ≤ 0 := by
    obtain ⟨hD,hR,hN⟩ := hg y (interior_subset hy)
    have hn := h y (by rwa [interior_Icc] at hy)
    rw [numerator_eq m hD hR hN] at hn
    have hpos : 0 < p.D y ^ 2 * p.R y ^ 2 * p.N y := by positivity
    split at hn
    · rename_i hh
      rw [if_pos hh]
      exact nonneg_of_mul_nonneg_left hn hpos
    · rename_i hh
      rw [if_neg hh]
      exact nonpos_of_mul_nonpos_left hn hpos
  have hab := hx.1.trans hx.2
  cases up
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv h1 hs
    have hmono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc hd' hs
    have hfx := hmono hx (right_mem_Icc.mpr hab) hx.2
    unfold f at hfx
    rcases le_total 0 m with hm|hm
    · linarith [mul_le_mul_of_nonneg_left hx.1 hm]
    · linarith [mul_le_mul_of_nonpos_left hx.2 hm]
  · simp only [↓reduceIte] at hv h1 hs
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc hd' hs
    have hfx := hmono (left_mem_Icc.mpr hab) hx hx.1
    unfold f at hfx
    rcases le_total 0 m with hm|hm
    · linarith [mul_le_mul_of_nonneg_left hx.1 hm]
    · linarith [mul_le_mul_of_nonpos_left hx.2 hm]

structure Segment where
  stop : ℕ
  slope : ℤ
  up : Bool
  logD : ℤ
  logRatio : ℤ

def witness (n : ℤ) : Fr := ⟨n,10^20⟩

def checkAt (p : Curve Fr) (a b m : Fr) (s : Segment) :=
  let l := witness s.logD
  let r := witness s.logRatio
  let v := p.valueAt a l r
  p.endpoint a l r && Fr.le 0 v && Fr.le 0 (v + m * (b-a))

def segmentCheck (G : Grid) (p : Curve ℤ) (i : ℕ) (s : Segment) :=
  let f := p.frac G
  let a := rational G i
  let b := rational G s.stop
  let m := rational G s.slope
  decide (i ≤ s.stop) && f.gapCheck b &&
    p.derivativeCheck G i s.stop s.slope s.up &&
    f.checkAt (if s.up then a else b) (if s.up then b else a) m s

set_option maxHeartbeats 1200000 in
theorem segmentCheck_sound {G : Grid} {p : Curve ℤ} {i : ℕ} {s : Segment}
    (hs : 0 < G.scale) (hk : 0 ≤ p.k)
    (hc : segmentCheck G p i s = true) :
    i ≤ s.stop ∧ ∀ x ∈ Icc ((i:ℝ)/G.scale) ((s.stop:ℝ)/G.scale), (p.real G).ValidAt x := by
  simp only [segmentCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hi,hb⟩,hd⟩,he⟩ := hc
  have hb' := gapCheck_sound hb
  simp only [frac_real p hs, rational, Fr.val_mk _ hs, Int.cast_natCast] at hb'
  let r := p.real G
  let a := (i:ℝ)/G.scale
  let b := (s.stop:ℝ)/G.scale
  have hg (x : ℝ) (hx : x ∈ Icc a b) : 0 < r.D x ∧ 0 < r.R x ∧ 0 < r.N x := by
    have h12 : 0 < r.D x ∧ 0 < r.R x := by
      rcases hx.2.eq_or_lt with h|h
      · exact h.symm ▸ hb'
      · obtain ⟨hD,hR,_⟩ := derivativeCheck_sound hs hd (show x ∈ Ico a b from ⟨hx.1,h⟩)
        exact ⟨hD,hR⟩
    have hx0 := le_trans (show 0 ≤ a by unfold a; positivity) hx.1
    have hk0 : 0 ≤ r.k := by change 0 ≤ (p.k:ℝ)/G.scale; positivity
    exact ⟨h12.1,h12.2, add_pos_of_pos_of_nonneg (mul_pos h12.1 h12.2) (mul_nonneg hk0 hx0)⟩
  simp only [checkAt, Bool.and_eq_true, Fr.le_iff, Fr.val_zero] at he
  have hv := endpoint_sound he.1.1
  have h1 := he.2
  rw [frac_real p hs] at hv
  simp only [Fr.val_add, Fr.val_mul, Fr.val_sub, apply_ite Fr.val,
    rational, Fr.val_mk _ hs, Int.cast_natCast] at hv h1
  refine ⟨hi, ?_⟩
  intro x hx
  obtain ⟨hD,hR,hN⟩ := hg x hx
  refine ⟨hD,hR,hN,?_⟩
  apply from_slope r (m:=s.slope/G.scale) s.up hg _ hv he.1.2 h1 hx
  intro y hy
  exact (derivativeCheck_sound hs hd (show y ∈ Ico a b from ⟨hy.1.le,hy.2⟩)).2.2

def cover (G : Grid) (p : Curve ℤ) (last : ℕ) : ℕ → List Segment → Bool
  | i, [] => i == last
  | i, s::ss => segmentCheck G p i s && cover G p last s.stop ss

def check (G : Grid) (p : Curve ℤ) (first last : ℕ) (ss : List Segment) :=
  decide (0 < G.scale) && decide (0 ≤ p.k) && decide (first < last) && cover G p last first ss

theorem check_sound {G : Grid} {p : Curve ℤ} {first last : ℕ} {ss : List Segment}
    (h : check G p first last ss = true) :
    ∀ x ∈ Icc ((first:ℝ)/G.scale) ((last:ℝ)/G.scale), (p.real G).ValidAt x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,hk⟩,hl⟩,hc⟩ := h
  induction ss generalizing first with
  | nil => simp only [cover,beq_iff_eq] at hc; omega
  | cons s ss ih =>
    simp only [cover,Bool.and_eq_true] at hc
    obtain ⟨hi,hseg⟩ := segmentCheck_sound hs hk hc.1
    intro x hx
    rcases le_or_gt x ((s.stop:ℝ)/G.scale) with h|h
    · exact hseg x ⟨hx.1,h⟩
    have hj : s.stop < last := by
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < G.scale)).mp
        (h.trans_le hx.2)
    exact ih hc.2 hj x ⟨h.le,hx.2⟩

end SingularValueBounds.KL.GeneralUpper.Curve
