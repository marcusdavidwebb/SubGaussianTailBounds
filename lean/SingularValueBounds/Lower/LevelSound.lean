import SingularValueBounds.Lower.Levels
import Mathlib.Tactic.Ring

/-! # Soundness of a single level test in fixed-point units -/
namespace SingularValueBounds.Lower.Levels
open Finset

set_option maxHeartbeats 1500000

/-- The three continuous coordinates are scaled by the same positive
factor. The last bound is used only for costs above the intercept g. -/
structure Fits (s : Box) (x z K : ℝ) : Prop where
  x0 : 0 ≤ x
  xz : x ≤ z
  spread : scale * x ≤ s.p * z + s.c * (scale : ℝ)
  cap : K ≤ s.cap
  test : ∀ t ∈ s.tests, t.g < K → (K-t.g)*(x+t.h-scale) ≤ s.w * (scale : ℝ)

/-- A linear budget for the length of a superlevel set. -/
def Controls (l : Line) (x z K : ℝ) :=
  l.k < K → scale*x ≤ l.a*z + l.b*(scale:ℝ)

lemma scale_pos : (0:ℝ) < scale := by norm_num [scale]

private lemma positive_product {d k H c q b : ℝ} (hd : 0 < d) (hk : d < k)
    (hc : 0 ≤ c) (hq : 0 < q) (he : q*c ≤ d*b) (hb : b < q*H) (ht : k*H ≤ c) :
    False := by
  have h1 : q*c < q*(d*H) :=
    he.trans_lt (by simpa only [mul_left_comm d q, mul_assoc] using mul_lt_mul_of_pos_left hb hd)
  have h2 := (mul_lt_mul_iff_right₀ hq).mp h1
  have hp := pos_of_mul_pos_right (hc.trans_lt h2) hd.le
  exact (h2.trans (mul_lt_mul_of_pos_right hk hp)).not_ge ht

theorem passes_sound {s : Box} {l : Line} {t : Test} {x z K : ℝ}
    (hf : Fits s x z K) (ht : t ∈ s.tests) (ha : l.a < scale)
    (h : passes s l t = true) : Controls l x z K := by
  intro hK
  by_contra! hnot
  have hs := scale_pos
  have hx : l.b * (scale:ℝ) < ((scale:ℝ)-l.a)*x := by
    linarith only [hnot, mul_le_mul_of_nonneg_left hf.xz (Nat.cast_nonneg (α:=ℝ) l.a)]
  simp only [passes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hg, htest⟩ := h
  have hg' : (t.g:ℝ) < l.k := by exact_mod_cast hg
  have hk := hf.test t ht (hg'.trans hK)
  have hc : 0 ≤ s.w * (scale:ℝ) := by positivity
  rcases htest with he | ⟨hp,he⟩
  · have he' := (Nat.cast_le (α := ℝ)).mpr he
    push_cast [Nat.cast_sub ha.le, Nat.cast_sub hg.le] at he'
    apply positive_product (sub_pos.mpr hg') (sub_lt_sub_right hK _) hc
      (sub_pos.mpr (show (l.a:ℝ) < scale by exact_mod_cast ha))
      (b := l.b*(scale:ℝ) + ((scale:ℝ)-l.a)*(t.h-(scale:ℝ))) _ _ hk
    · linarith only [he']
    · linarith only [hx]
  · have hr : l.b * (s.p:ℝ) - l.a * (s.c:ℝ) < ((s.p:ℝ)-l.a)*x := by
      apply (mul_lt_mul_iff_right₀ hs).mp
      linarith only [mul_lt_mul_of_pos_left hnot
        (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hp) : (0:ℝ) < s.p),
        mul_le_mul_of_nonneg_left hf.spread (Nat.cast_nonneg (α:=ℝ) l.a)]
    have he' := (Nat.cast_le (α := ℝ)).mpr he
    push_cast [Nat.cast_sub hp.le, Nat.cast_sub hg.le] at he'
    apply positive_product (sub_pos.mpr hg') (sub_lt_sub_right hK _) hc
      (sub_pos.mpr (show (l.a:ℝ) < s.p by exact_mod_cast hp))
      (b := l.b*(s.p:ℝ) - l.a*(s.c:ℝ) + ((s.p:ℝ)-l.a)*(t.h-(scale:ℝ))) _ _ hk
    · linarith only [he']
    · linarith only [hr]

theorem good_sound {s : Box} {l : Line} {x z K : ℝ}
    (hf : Fits s x z K) (h : good s l = true) : Controls l x z K := by
  have hs := scale_pos
  by_cases ha : scale ≤ l.a
  · intro _
    have ha' : (scale:ℝ) ≤ l.a := by exact_mod_cast ha
    exact (mul_le_mul ha' hf.xz hf.x0 (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    ha, false_or, List.any_eq_true] at h
  rcases h with (hc | ⟨hp,hb⟩) | ⟨t,ht,he⟩
  · intro hK
    exact (hK.not_ge (hf.cap.trans (by exact_mod_cast hc))).elim
  · intro _
    have hp' : (s.p:ℝ) ≤ l.a := by exact_mod_cast hp
    have ha' : (l.a:ℝ) < scale := by exact_mod_cast (lt_of_not_ge ha)
    have hb' := (Nat.cast_le (α:=ℝ)).mpr hb
    push_cast [Nat.cast_sub (lt_of_not_ge ha).le, Nat.cast_sub (hp.trans (lt_of_not_ge ha).le)] at hb'
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr (hp'.trans_lt ha'))).mp
    linarith only [mul_le_mul_of_nonneg_left hf.spread (sub_nonneg.mpr ha'.le),
      mul_le_mul_of_nonneg_left hb' hs.le, mul_nonneg hs.le
        (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hf.xz))]
  · exact passes_sound hf ht (lt_of_not_ge ha) he

end SingularValueBounds.Lower.Levels
