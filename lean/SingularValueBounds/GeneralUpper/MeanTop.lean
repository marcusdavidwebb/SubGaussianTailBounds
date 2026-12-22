import SingularValueBounds.GeneralUpper.MeanRectangle
import SingularValueBounds.GeneralUpper.MomCoverageShape

/-!
# A distinguished large spectral coordinate

The same joint exponential estimate works up to and including rank one.
We use the tail exponent 0.47 on the last interval.
-/
open Set Real
namespace SingularValueBounds.KL.GeneralUpper
open Fr (nat)

def topCurve (s α a C W d : Fr) : Curve Fr :=
  ⟨C,s,W,-d,0,nat 2*s,nat 2*(s*a+α),-(nat 4*s),1/nat 2,0,0,0,false⟩

lemma topCurve_bound {s α a C W d lo hi : Fr} {e : Curve.Evidence} {x : ℝ}
    (h : (topCurve s α a C W d).verify lo hi e = true)
    (hx : x ∈ Icc lo.val hi.val) :
    tilt s.val α.val a.val x < 1 ∧
      -log (1-tilt s.val α.val a.val x)/2-s.val*x ≤ C.val + W.val*x^2-d.val*x^3 := by
  obtain ⟨hD,_,_,ht⟩ := Curve.verify_sound h x hx
  have hd : ((topCurve s α a C W d).map Fr.val).D x = 1-tilt s.val α.val a.val x := by
    simp [topCurve,Curve.map,Curve.D,Curve.E,tilt]
    ring
  rw [Curve.score, hd] at ht
  rw [hd] at hD
  simp [topCurve,Curve.map,Curve.T] at ht
  exact ⟨by linarith, by linarith only [ht]⟩

structure TopPiece where
  lo : Fr
  hi : Fr
  slope : Fr
  left : Fr
  right : Fr
  first : Curve.Evidence
  firstTop : Curve.Evidence
  last : Curve.Evidence
  lastTop : Curve.Evidence

def TopPiece.check (s α k l r H : Fr) (w : TopPiece) :=
  (topCurve s α w.lo 0 w.left w.slope).verify 0 r w.first &&
  (topCurve s α w.lo (H-w.left+w.slope*w.lo) w.left w.slope).verify k l w.firstTop &&
  (topCurve s α w.hi 0 w.right w.slope).verify 0 r w.last &&
  (topCurve s α w.hi (H-w.right+w.slope*w.hi) w.right w.slope).verify k l w.lastTop

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}

private lemma topSum {s α a W d H k l r : Fr}
    {e f : Curve.Evidence} (hx : ∀ i, 0 < x i) (h₂ : ∑ i, x i^2=1) (i : ι)
    (htop : x i ∈ Icc k.val l.val) (hrest : ∀ j, j ≠ i → x j ≤ r.val)
    (h : (topCurve s α a 0 W d).verify 0 r e = true)
    (h' : (topCurve s α a (H-W+d*a) W d).verify k l f = true) :
    (∀ j, tilt s.val α.val a.val (x j) < 1) ∧
    (∑ j, (-log (1-tilt s.val α.val a.val (x j))/2-s.val*x j)) ≤
      H.val+d.val*(a.val-normalizedUpperMean x) := by
  have hc (j) : tilt s.val α.val a.val (x j) < 1 ∧
      -log (1-tilt s.val α.val a.val (x j))/2-s.val*x j ≤
        (if j=i then (H.val-W.val+d.val*a.val) else 0)+W.val*x j^2-d.val*x j^3 := by
    by_cases he : j=i
    · subst j
      simpa only [if_true,Fr.val_add,Fr.val_sub,Fr.val_mul] using topCurve_bound h' htop
    · rw [if_neg he]
      simpa only [Fr.val_zero] using topCurve_bound h
        (show x j ∈ Icc (0:Fr).val r.val from ⟨by simpa using (hx j).le,hrest j he⟩)
  refine ⟨fun j => (hc j).1,(Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (hc j).2)).trans ?_⟩
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h₂]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, normalizedUpperMean]
  exact le_of_eq (by ring)

variable [Nonempty ι]

def topProfile (s α k l r M H : Fr) (ws : List TopPiece) :=
  intervalsCover TopPiece.lo TopPiece.hi M 0 ws &&
    ws.all (TopPiece.check s α k l r H)

set_option maxHeartbeats 1400000 in
lemma topProfile_sound {s α k l r M H : Fr} {ws : List TopPiece}
    (h : topProfile s α k l r M H ws = true)
    (hx : ∀ i, 0 < x i) (h₂ : ∑ i, x i^2=1) (i : ι)
    (htop : x i ∈ Icc k.val l.val) (hrest : ∀ j, j ≠ i → x j ≤ r.val)
    (hm : normalizedUpperMean x ≤ M.val) :
    (∀ j, A x s.val α.val j < 1) ∧ J x s.val α.val ≤ H.val := by
  rw [topProfile,Bool.and_eq_true,List.all_eq_true] at h
  have hpos : 0 < normalizedUpperMean x := Finset.sum_pos
    (fun j _ => pow_pos (hx j) _) Finset.univ_nonempty
  rcases intervalsCover_sound h.1 (show (0:Fr).val ≤ normalizedUpperMean x by
      simpa using hpos.le) hm with he | ⟨w,hw,hμ⟩
  · simp only [Fr.val_zero] at he
    exact (hpos.ne' he).elim
  have hcheck := h.2 w hw
  simp only [TopPiece.check,Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := hcheck
  obtain ⟨hl,hL⟩ := topSum hx h₂ i htop hrest h0 h1
  obtain ⟨hr,hR⟩ := topSum hx h₂ i htop hrest h2 h3
  rw [← segment_eq_Icc (hμ.1.trans hμ.2)] at hμ
  obtain ⟨u,v,hu,hv,hs,he⟩ := hμ
  simp only [smul_eq_mul] at he
  let l' := fun j => tilt s.val α.val w.lo.val (x j)
  let r' := fun j => tilt s.val α.val w.hi.val (x j)
  have hg (j) : A x s.val α.val j < 1 ∧
      -log (1-A x s.val α.val j)/2-s.val*x j ≤
      u*(-log (1-l' j)/2-s.val*x j)+v*(-log (1-r' j)/2-s.val*x j) := by
    have hid : u*(1-l' j)+v*(1-r' j) = 1-A x s.val α.val j := by
      unfold A l' r' tilt
      linear_combination (1-2*s.val*(x j-2*x j^3)-2*α.val*x j^2)*hs -
        (2*s.val*x j^2)*he
    have hpl : 0 < 1-l' j := sub_pos.mpr (hl j)
    have hpr : 0 < 1-r' j := sub_pos.mpr (hr j)
    have hp := strictConcaveOn_log_Ioi.concaveOn.2
      (mem_Ioi.mpr hpl) (mem_Ioi.mpr hpr) hu hv hs
    simp only [smul_eq_mul,hid] at hp
    refine ⟨?_,?_⟩
    · have ht : 0 < u*(1-l' j)+v*(1-r' j) := by
        rcases hu.eq_or_lt with hu'|hu'
        · have hv' : 0 < v := by linarith
          positivity
        · positivity
      linarith
    · linarith only [hp,congrArg (fun t => t*s.val*x j) hs]
  refine ⟨fun j => (hg j).1,(Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (hg j).2)).trans ?_⟩
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hL hu)
    (mul_le_mul_of_nonneg_left hR hv)).trans ?_
  linarith only [congrArg (fun t => t*(H.val-w.slope.val*normalizedUpperMean x)) hs,
    congrArg (fun t => t*w.slope.val) he]

end SingularValueBounds.KL.GeneralUpper
