import SingularValueBounds.LowerSupport.Score

/-! Packed coefficient tests for the two possible derivative formulas. -/
open Set
namespace SingularValueBounds.LowerSupport.Form
open KL.GeneralUpper Pack

def weightedMode (p : Form ℤ) := !(p.c == 0 && p.h == 0)
def packed (G : Grid) (p : Form ℤ) := p.map (Gr.ofInt (G:=G))
noncomputable def real (G : Grid) (p : Form ℤ) := p.map (fun n : ℤ => (n:ℝ)/G.scale)
def frac (G : Grid) (p : Form ℤ) := p.map (Curve.rational G)

def derivativeCheck (G : Grid) (p : Form ℤ) (a b : ℕ) (m : ℤ) (up : Bool) :=
  let P := p.packed G
  let x := Gr.coord (G:=G) a b
  let eps := Gr.ofInt (G:=G) 1
  let z := if p.weightedMode then P.weighted x (Gr.ofInt m) else P.plain x (Gr.ofInt m)
  (P.D x - eps).check && (!p.weightedMode || (P.E x - eps).check) &&
    (if up then z else 0-z).check

private lemma rep0 {G : Grid} (t : ℝ) : (0:Gr G).Rep t 0 := by
  simpa only [Nat.cast_zero] using! (Gr.rep_nat (G:=G) (t:=t) 0)

private lemma rep1 {G : Grid} (t : ℝ) : (1:Gr G).Rep t 1 := by
  simpa only [Nat.cast_one] using! (Gr.rep_nat (G:=G) (t:=t) 1)

set_option maxHeartbeats 800000 in
private lemma form_rep (G : Grid) (hs : 0 < G.scale) (p : Form ℤ)
    {t x : ℝ} {u : Gr G} (hu : u.Rep t x) (m : ℤ) :
    let P := p.packed G
    let r := p.real G
    (P.D u).Rep t (r.D x) ∧ (P.E u).Rep t (r.E x) ∧
      (P.plain u (Gr.ofInt m)).Rep t (r.plain x (m/G.scale)) ∧
      (P.weighted u (Gr.ofInt m)).Rep t (r.weighted x (m/G.scale)) := by
  intro P r
  have h (n : ℤ) := Gr.rep_ofInt (t:=t) hs n
  have h2 := (h p.s).add (h p.s)
  have h4 := h2.add h2
  have he : (P.E u).Rep t (r.E x) := h2.add (hu.mul ((h p.e).sub (hu.mul h4)))
  have he' : (P.E' u).Rep t (r.E' x) := (h p.e).sub (hu.mul (h4.add h4))
  have hd : (P.D u).Rep t (r.D x) := (rep1 t).sub (hu.mul he)
  have hd' : (P.D' u).Rep t (r.D' x) := (rep0 t).sub (he.add (hu.mul he'))
  have ht : (P.T' u).Rep t (r.T' x) := by
    have hu2 := (h p.u).add (h p.u)
    have hv3 := ((h p.v).add (h p.v)).add (h p.v)
    have hw2 := (h p.w).add (h p.w)
    exact (h p.s).add (hu.mul (hu2.add (hu.mul (hv3.sub (hu.mul (hw2.add hw2))))))
  have hb := (ht.sub (h m)).mul hd
  have hp : (P.plain u (Gr.ofInt m)).Rep t (r.plain x (m/G.scale)) := (hb.add hb).add hd'
  refine ⟨hd,he,hp,?_⟩
  have hL := ((h p.h).mul hu).mul ((hd.add hd).sub (hu.mul hd'))
  have hR := ((h p.c).mul hu).mul
    ((((hd.sub (hu.mul hd')).mul ((he.mul he).add ((rep1 t).add (rep1 t)))).mul he).sub
      (((hu.add hu).mul hd).mul he'))
  exact (((((hp.mul hd).sub (hL.add hL)).mul hd).mul he).mul he).mul he |>.sub
    ((hR.add hR).add (hR.add hR))

theorem derivativeCheck_sound {G : Grid} {p : Form ℤ} {a b : ℕ} {m : ℤ}
    {up : Bool} (hs : 0 < G.scale) (hc : derivativeCheck G p a b m up = true)
    {x : ℝ} (hx : x ∈ Ico ((a:ℝ)/G.scale) ((b:ℝ)/G.scale)) :
    let r := p.real G
    0 < r.D x ∧ (0 < r.E x ∨ r.c=0) ∧
      (if up then m/G.scale ≤ r.slope x else r.slope x ≤ m/G.scale) := by
  intro r
  simp only [derivativeCheck, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨t, ht, hu⟩ := Gr.interval_chart hs hx
  obtain ⟨hd,he,hp,hw⟩ := form_rep G hs p hu m
  have hε := Gr.rep_ofInt (t:=t) hs 1
  have h₀ : (0:ℝ) < (↑(1:ℤ):ℝ)/G.scale := by positivity
  have hD : 0 < r.D x := h₀.trans_le (sub_nonneg.mp ((hd.sub hε).nonneg ht hs hc.1.1))
  have hmain {z : Gr G} {v : ℝ} (hz : z.Rep t v)
      (check : (if up then z else 0-z).check = true)
      {d : ℝ} (hpos : 0 < d) (heq : v = (r.slope x-m/G.scale)*d) :
      if up then m/G.scale ≤ r.slope x else r.slope x ≤ m/G.scale := by
    cases up
    · have h := sub_nonneg.mp (((rep0 t).sub hz).nonneg ht hs check)
      rw [heq] at h
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h hpos)
    · have h := hz.nonneg ht hs check
      rw [heq] at h
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h hpos)
  cases hh : p.weightedMode
  · have hz : p.c = 0 ∧ p.h = 0 := by simpa [weightedMode] using hh
    have h1 : r.c = 0 := by simp [r,real,map,hz.1]
    have h2 : r.h = 0 := by simp [r,real,map,hz.2]
    simp only [hh,Bool.false_eq_true,↓reduceIte] at hc
    exact ⟨hD,Or.inr h1,hmain hp hc.2 (by positivity) (plain_derivative h2 h1 hD)⟩
  · have hE : 0 < r.E x :=
      h₀.trans_le (sub_nonneg.mp ((he.sub hε).nonneg ht hs
        (hc.1.2.resolve_left (by simp [hh]))))
    simp only [hh,↓reduceIte] at hc
    exact ⟨hD,Or.inl hE,hmain hw hc.2 (by positivity) (weighted_derivative hD hE)⟩

end SingularValueBounds.LowerSupport.Form
