import SingularValueBounds.LowerSupport.ScorePack

/-! From a signed derivative bound and one endpoint to a closed interval. -/
open Real Set
namespace SingularValueBounds.LowerSupport.Form
open KL.GeneralUpper Pack
open Fr (nat)

def ValidAt (p : Form ℝ) (x : ℝ) :=
  0 < p.D x ∧ (0 < p.E x ∨ p.c = 0) ∧ 0 ≤ p.score x

lemma val_map (p : Form ℤ) {G : Grid} (hs : 0 < G.scale) :
    (p.frac G).map Fr.val = p.real G := by
  simp [frac,real,map,Curve.rational,Fr.val_mk _ hs]

private lemma val_T (p : Form Fr) (x : Fr) : (p.T x).val = (p.map Fr.val).T x.val := by
  simp [T,map]

private lemma val_E (p : Form Fr) (x : Fr) : (p.E x).val = (p.map Fr.val).E x.val := by
  simp [E,map]

private lemma val_D (p : Form Fr) (x : Fr) : (p.D x).val = (p.map Fr.val).D x.val := by
  simp [D,map,val_E]

def value (p : Form Fr) (x l : Fr) :=
  p.T x + l/nat 2 - p.h*x^2/p.D x - p.c*x^2*(1+nat 2/p.E x^2)/p.D x^2

structure Step where
  stop : ℕ
  slope : ℤ
  up : Bool
  logD : ℤ

def endpoint (p : Form Fr) (a b m : Fr) (s : Step) :=
  let x := if s.up then a else b
  let l := Curve.witness s.logD
  let v := p.value x l
  Fr.certLog 128 (p.D x) l && Fr.le 0 v &&
  (if s.up then Fr.le 0 (v+m*(b-a)) else m.same 0)

def segmentCheck (G : Grid) (p : Form ℤ) (i : ℕ) (s : Step) :=
  let f := p.frac G
  let a := Curve.rational G i
  let b := Curve.rational G s.stop
  let m := Curve.rational G s.slope
  decide (i ≤ s.stop) && Fr.lt 0 (f.D b) && (Fr.lt 0 (f.E b) || f.c.same 0) &&
    p.derivativeCheck G i s.stop s.slope s.up && f.endpoint a b m s

private lemma endpoint_sound {p : Form Fr} {a b m : Fr} {s : Step}
    (h : p.endpoint a b m s = true) :
    let f := p.map Fr.val
    let x := if s.up then a.val else b.val
    0 ≤ f.score x ∧ (if s.up then 0 ≤ f.score x+m.val*(b.val-a.val) else m.val=0) := by
  simp only [endpoint, Bool.and_eq_true] at h
  obtain ⟨⟨hlog,hv⟩,hr⟩ := h
  let x := if s.up then a else b
  let l := Curve.witness s.logD
  have hle : (p.value x l).val ≤ (p.map Fr.val).score x.val := by
    have hl : l.val ≤ log ((p.map Fr.val).D x.val) := by
      rw [← val_D]; exact Fr.certLog_sound (by decide) hlog
    simp only [value,score,Fr.val_sub,Fr.val_add,Fr.val_mul,Fr.val_one,Fr.val_nat,
      Fr.val_div,Fr.val_pow,val_T,val_E,val_D,Nat.cast_ofNat]
    exact sub_le_sub (sub_le_sub (add_le_add le_rfl
      (div_le_div_of_nonneg_right hl (by norm_num))) le_rfl) le_rfl
  rw [Fr.le_iff, Fr.val_zero] at hv
  have h₁ : 0 ≤ (p.map Fr.val).score x.val := hv.trans hle
  dsimp only
  rw [← apply_ite Fr.val]
  refine ⟨h₁,?_⟩
  cases hu : s.up
  · simp only [hu,Bool.false_eq_true,↓reduceIte,Fr.same_iff,Fr.val_zero] at hr
    exact hr
  · simp only [hu,↓reduceIte,Fr.le_iff,Fr.val_zero,Fr.val_add,Fr.val_mul,Fr.val_sub] at hr
    simp only [x,hu,↓reduceIte] at hle
    exact hr.trans (add_le_add hle le_rfl)

private lemma slope_bound {p : Form ℝ} {a b m : ℝ} (up : Bool)
    (hg : ∀ x ∈ Icc a b, 0 < p.D x ∧ (0 < p.E x ∨ p.c=0))
    (hd : ∀ x ∈ Ico a b, if up then m ≤ p.slope x else p.slope x ≤ m)
    (he : let x := if up then a else b
          0 ≤ p.score x ∧ (if up then 0 ≤ p.score x+m*(b-a) else m=0))
    (x : ℝ) (hx : x ∈ Icc a b) : p.ValidAt x := by
  refine ⟨(hg x hx).1,(hg x hx).2,?_⟩
  have hdiff (y : ℝ) (hy : y ∈ Icc a b) := deriv_score (hg y hy).1 (hg y hy).2
  have hc : ContinuousOn p.score (Icc a b) :=
    fun y hy => (hdiff y hy).continuousAt.continuousWithinAt
  have hd' : DifferentiableOn ℝ p.score (interior (Icc a b)) :=
    fun y hy => (hdiff y (interior_subset hy)).differentiableAt.differentiableWithinAt
  have hmd (y) (hy : y ∈ interior (Icc a b)) :
      if up then m ≤ deriv p.score y else deriv p.score y ≤ m := by
    rw [(hdiff y (interior_subset hy)).deriv]
    rw [interior_Icc] at hy
    exact hd y ⟨hy.1.le,hy.2⟩
  have hab := hx.1.trans hx.2
  cases up
  · simp only [Bool.false_eq_true,↓reduceIte] at he hmd
    have hh := (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hc hd' hmd
      x hx b (right_mem_Icc.mpr hab) hx.2
    rw [he.2] at hh
    linarith only [hh,he.1]
  · simp only [↓reduceIte] at he hmd
    have hh := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hc hd' hmd
      a (left_mem_Icc.mpr hab) x hx hx.1
    rcases le_total 0 m with hm|hm
    · linarith only [hh,he.1,mul_le_mul_of_nonneg_left hx.1 hm]
    · linarith only [hh,he.2,mul_le_mul_of_nonpos_left hx.2 hm]

theorem segmentCheck_sound {G : Grid} {p : Form ℤ} {i : ℕ} {s : Step}
    (hs : 0 < G.scale) (h : segmentCheck G p i s = true) :
    i ≤ s.stop ∧ ∀ x ∈ Icc ((i:ℝ)/G.scale) ((s.stop:ℝ)/G.scale), (p.real G).ValidAt x := by
  simp only [segmentCheck, Bool.and_eq_true, Bool.or_eq_true, Fr.lt_iff, Fr.same_iff,
    Fr.val_zero, val_D, val_E, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hi,hD⟩,hE⟩,hd⟩,he⟩ := h
  have h₁ := endpoint_sound he
  have hc : (p.frac G).c.val = (p.real G).c := congrArg Form.c (val_map p hs)
  rw [hc] at hE
  simp only [val_map p hs, Curve.rational, Fr.val_mk _ hs, Int.cast_natCast] at hD hE h₁
  refine ⟨hi, slope_bound s.up ?_ (fun x hx => (derivativeCheck_sound hs hd hx).2.2) h₁⟩
  intro x hx
  rcases hx.2.eq_or_lt with he|he
  · exact he.symm ▸ And.intro hD hE
  have hmid := derivativeCheck_sound hs hd
    (show x ∈ Ico ((i:ℝ)/G.scale) ((s.stop:ℝ)/G.scale) from ⟨hx.1,he⟩)
  exact ⟨hmid.1,hmid.2.1⟩

end SingularValueBounds.LowerSupport.Form
