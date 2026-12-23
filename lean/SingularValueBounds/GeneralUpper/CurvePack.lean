import SingularValueBounds.GeneralUpper.Curve
import SingularValueBounds.GeneralUpper.Grade

/-! Exact sign tests for the derivative numerator and the two factors. -/
open Set
namespace SingularValueBounds.KL.GeneralUpper
open Pack

instance {G : Grid} : One (Gr G) := ⟨Gr.nat 1⟩
instance {G : Grid} : Zero (Gr G) := ⟨Gr.nat 0⟩

namespace Curve

def rational (G : Grid) (n : ℤ) : Fr := ⟨n,G.scale⟩
noncomputable def real (G : Grid) (p : Curve ℤ) := p.map (fun n : ℤ => (n:ℝ)/G.scale)
def packed (G : Grid) (p : Curve ℤ) := p.map (Gr.ofInt (G:=G))

def derivativeCheck (G : Grid) (p : Curve ℤ) (a b : ℕ) (m : ℤ) (up : Bool) :=
  let P := p.packed G
  let x := Gr.coord (G:=G) a b
  let eps := Gr.ofInt (G:=G) 1
  let z := P.numerator x (Gr.ofInt m)
  (P.D x - eps).check && (P.R x - eps).check &&
    (if up then z else 0-z).check

private lemma rep0 {G : Grid} (t : ℝ) : (0:Gr G).Rep t 0 := by
  simpa only [Nat.cast_zero] using! (Gr.rep_nat (G:=G) (t:=t) 0)

private lemma rep1 {G : Grid} (t : ℝ) : (1:Gr G).Rep t 1 := by
  simpa only [Nat.cast_one] using! (Gr.rep_nat (G:=G) (t:=t) 1)

set_option maxHeartbeats 1600000 in
private theorem curve_rep (G : Grid) (hs : 0 < G.scale) (p : Curve ℤ)
    {t x : ℝ} {u : Gr G} (hu : u.Rep t x) (m : ℤ) :
    let P := p.packed G
    let r := p.real G
    (P.D u).Rep t (r.D x) ∧ (P.R u).Rep t (r.R x) ∧
      (P.numerator u (Gr.ofInt m)).Rep t (r.numerator x (m/G.scale)) := by
  intro P r
  have h (n : ℤ) := Gr.rep_ofInt (t:=t) hs n
  have he : (P.E u).Rep t (r.E x) :=
    (h p.u).add (hu.mul ((h p.v).add (hu.mul (h p.w))))
  have he' : (P.E' u).Rep t (r.E' x) :=
    (h p.v).add (hu.mul ((h p.w).add (h p.w)))
  have hd : (P.D u).Rep t (r.D x) := (rep1 t).sub (hu.mul he)
  have hd' : (P.D' u).Rep t (r.D' x) := (rep0 t).sub (he.add (hu.mul he'))
  have hr : (P.R u).Rep t (r.R x) := by
    unfold R
    change (if p.weighted then P.E u else 1).Rep t (if p.weighted then r.E x else 1)
    split
    · exact he
    · exact rep1 _
  have hr' : (P.R' u).Rep t (r.R' x) := by
    unfold R'
    change (if p.weighted then P.E' u else 0).Rep t (if p.weighted then r.E' x else 0)
    split
    · exact he'
    · exact rep0 _
  have hn : (P.N u).Rep t (r.N x) := (hd.mul hr).add ((h p.k).mul hu)
  have hn' : (P.N' u).Rep t (r.N' x) := ((hd'.mul hr).add (hd.mul hr')).add (h p.k)
  have ht' : (P.T' u).Rep t (r.T' x) := by
    have hc := (h p.c).add (h p.c)
    have hd3 := ((h p.d).add (h p.d)).add (h p.d)
    have he2 := (h p.e).add (h p.e)
    exact (h p.b).add (hu.mul (hc.add (hu.mul (hd3.add (hu.mul (he2.add he2))))))
  refine ⟨hd,hr,?_⟩
  have hA := (((ht'.sub (h m)).mul hd).mul hd).add ((((h p.j).sub (h p.y)).mul hd').mul hd)
  have hB := ((h p.h).mul hu).mul ((hd.add hd).sub (hu.mul hd'))
  have hC := (hr'.mul hr).add ((h p.k).mul (hr.sub (hu.mul hr')))
  have hL := (((hA.sub hB).mul hr).mul hr).mul hn
  have hR := (((h p.y).mul hd).mul hd).mul (((hn'.mul hr).mul hr).sub (hn.mul hC))
  exact hL.add hR

theorem derivativeCheck_sound {G : Grid} {p : Curve ℤ} {a b : ℕ} {m : ℤ}
    {up : Bool} (hs : 0 < G.scale) (hc : derivativeCheck G p a b m up = true)
    {x : ℝ} (hx : x ∈ Ico ((a:ℝ)/G.scale) ((b:ℝ)/G.scale)) :
    let r := p.real G
    0 < r.D x ∧ 0 < r.R x ∧
      (if up then 0 ≤ r.numerator x (m/G.scale) else r.numerator x (m/G.scale) ≤ 0) := by
  intro r
  simp only [derivativeCheck, Bool.and_eq_true] at hc
  obtain ⟨t, ht, hu⟩ := Gr.interval_chart hs hx
  obtain ⟨hd,hr,hn⟩ := curve_rep G hs p hu m
  have he := Gr.rep_ofInt (t:=t) hs 1
  have h₁ := (hd.sub he).nonneg ht hs hc.1.1
  have h₂ := (hr.sub he).nonneg ht hs hc.1.2
  have h₀ : (0:ℝ) < (↑(1:ℤ):ℝ)/G.scale := by positivity
  refine ⟨h₀.trans_le (sub_nonneg.mp h₁), h₀.trans_le (sub_nonneg.mp h₂), ?_⟩
  split
  · rename_i hh
    rw [if_pos hh] at hc
    exact hn.nonneg ht hs hc.2
  · rename_i hh
    rw [if_neg hh] at hc
    exact sub_nonneg.mp (((rep0 t).sub hn).nonneg ht hs hc.2)

end Curve
end SingularValueBounds.KL.GeneralUpper
