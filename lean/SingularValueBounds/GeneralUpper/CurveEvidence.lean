import SingularValueBounds.GeneralUpper.CurveCertificate

/-! Binding packed certificates to the rational inputs used in the application. -/
open Set
namespace SingularValueBounds.KL.GeneralUpper
open Pack

def Fr.same (x y : Fr) := x.le y && y.le x
lemma Fr.same_iff (x y : Fr) : x.same y = true ↔ x.val = y.val := by
  rw [Fr.same, Bool.and_eq_true, Fr.le_iff, Fr.le_iff, ← le_antisymm_iff]

namespace Curve

def matchesInput (p q : Curve Fr) :=
  p.a.same q.a && p.b.same q.b && p.c.same q.c && p.d.same q.d && p.e.same q.e &&
    p.u.same q.u && p.v.same q.v && p.w.same q.w && p.j.same q.j && p.h.same q.h &&
    p.y.same q.y && p.k.same q.k && (p.weighted == q.weighted)

theorem matchesInput_sound {p q : Curve Fr} (h : p.matchesInput q = true) :
    p.map Fr.val = q.map Fr.val := by
  simp only [matchesInput, Bool.and_eq_true, Fr.same_iff, beq_iff_eq] at h
  unfold map
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hu⟩,hv⟩,hw⟩,hj⟩,hh⟩,hy⟩,hk⟩,ht⟩ := h
  rw [ha,hb,hc,hd,he,hu,hv,hw,hj,hh,hy,hk,ht]

structure Evidence where
  grid : Grid
  poly : Curve ℤ
  first : ℕ
  last : ℕ
  segments : List Segment

def verify (p : Curve Fr) (lo hi : Fr) (e : Evidence) :=
  p.matchesInput (e.poly.frac e.grid) &&
    (rational e.grid e.first).le lo && hi.le (rational e.grid e.last) &&
    check e.grid e.poly e.first e.last e.segments

theorem verify_sound {p : Curve Fr} {lo hi : Fr} {e : Evidence}
    (h : p.verify lo hi e = true) :
    ∀ x ∈ Icc lo.val hi.val, (p.map Fr.val).ValidAt x := by
  simp only [verify, Bool.and_eq_true, Fr.le_iff] at h
  obtain ⟨⟨⟨he,hl⟩,hr⟩,hc⟩ := h
  have hs : 0 < e.grid.scale := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1
  rw [matchesInput_sound he, frac_real e.poly hs]
  simp only [rational, Fr.val_mk _ hs, Int.cast_natCast] at hl hr
  intro x hx
  exact check_sound hc x ⟨hl.trans hx.1, hx.2.trans hr⟩

end Curve
end SingularValueBounds.KL.GeneralUpper
