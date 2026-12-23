import SingularValueBounds.LowerSupport.Segment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Coordinate coverage. Convexity in the squared coordinate excludes a
single middle interval when the cubic spectral mean is large. -/
open Set Real
namespace SingularValueBounds.LowerSupport
open KL KL.GeneralUpper

private lemma cubes {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hx : x ∈ Icc a b) :
    x^3+√(1-x^2)^3 ≤ max (a^3+√(1-a^2)^3) (b^3+√(1-b^2)^3) := by
  have hx0 := ha.trans hx.1
  have hb0 := hx0.trans hx.2
  have ha' := hx.1.trans (hx.2.trans hb)
  have hz : x^2 ∈ Icc (a^2) (b^2) := ⟨pow_le_pow_left₀ ha hx.1 2, pow_le_pow_left₀ hx0 hx.2 2⟩
  rw [← segment_eq_Icc (hz.1.trans hz.2)] at hz
  obtain ⟨u,v,hu,hv,hs,he⟩ := hz
  simp only [smul_eq_mul] at he
  have hcc := convexOn_rpow (by norm_num : (1:ℝ) ≤ 3/2)
  have h₁ := hcc.2 (mem_Ici.mpr (sq_nonneg a)) (mem_Ici.mpr (sq_nonneg b)) hu hv hs
  have h₂ := hcc.2 (show 1-a^2 ∈ Ici (0:ℝ) from mem_Ici.mpr (by nlinarith))
    (show 1-b^2 ∈ Ici (0:ℝ) from mem_Ici.mpr (by nlinarith)) hu hv hs
  have hd : u*(1-a^2)+v*(1-b^2) = 1-x^2 := by linarith
  have heq (t : ℝ) (ht : 0 ≤ t) : t^((3:ℝ)/2) = (√t)^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht]
    norm_num
  simp only [smul_eq_mul,he,heq _ (sq_nonneg _),Real.sqrt_sq ha,Real.sqrt_sq hb0,
    Real.sqrt_sq hx0] at h₁
  simp only [smul_eq_mul,hd,heq (1-a^2) (by nlinarith),heq (1-b^2) (by nlinarith),
    heq (1-x^2) (by nlinarith [hx.2])] at h₂
  generalize hc : max (a^3+√(1-a^2)^3) (b^3+√(1-b^2)^3) = M
  linarith only [h₁,h₂, mul_le_mul_of_nonneg_left (le_max_left _ _ |>.trans hc.le) hu,
    mul_le_mul_of_nonneg_left (le_max_right _ _ |>.trans hc.le) hv,
    congrArg (fun t => t*M) hs]

def skip (a m : Fr) :=
  Fr.le a 1 && Fr.lt (a^3) m && Fr.lt ((1-a^2)^3) ((m-a^3)^2)

private lemma skip_sound {a m : Fr} (ha : 0 ≤ a.val) (hs : skip a m = true) :
    a.val ≤ 1 ∧ a.val^3+√(1-a.val^2)^3 < m.val := by
  simp only [skip, Bool.and_eq_true, Fr.le_iff, Fr.lt_iff, Fr.val_one,
    Fr.val_pow, Fr.val_sub] at hs
  obtain ⟨⟨h,h1⟩,h2⟩ := hs
  have hh : 0 ≤ 1-a.val^2 := by nlinarith
  have ht : (√(1-a.val^2)^3)^2 = (1-a.val^2)^3 := by
    rw [← pow_mul, mul_comm 3, pow_mul, Real.sq_sqrt hh]
  refine ⟨h,?_⟩
  linarith only [(sq_lt_sq₀ (by positivity : 0 ≤ √(1-a.val^2)^3)
    (sub_nonneg.mpr h1.le)).mp (ht.trans_lt h2)]

namespace Form
open Pack
def cover (G : Grid) (p : Form ℤ) (last : ℕ) : ℕ → List Step → Bool
  | i, [] => i == last
  | i, s::ss => segmentCheck G p i s && cover G p last s.stop ss

theorem cover_sound {G : Grid} {p : Form ℤ} {first last : ℕ} {ss : List Step}
    (hs : 0 < G.scale) (hl : first < last) (hc : cover G p last first ss = true) :
    ∀ x ∈ Icc ((first:ℝ)/G.scale) ((last:ℝ)/G.scale), (p.real G).ValidAt x := by
  induction ss generalizing first with
  | nil => simp only [cover,beq_iff_eq] at hc; omega
  | cons s ss ih =>
    simp only [cover,Bool.and_eq_true] at hc
    obtain ⟨hi,hseg⟩ := segmentCheck_sound hs hc.1
    intro x hx
    rcases le_or_gt x ((s.stop:ℝ)/G.scale) with h|h
    · exact hseg x ⟨hx.1,h⟩
    have hj : s.stop < last := by
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < G.scale)).mp
        (h.trans_le hx.2)
    exact ih hj hc.2 x ⟨h.le,hx.2⟩

end Form

open Pack
structure RightSpan where
  start : ℕ
  stop : ℕ
  steps : List Form.Step

structure Endpoint where
  height : ℤ
  logD : ℤ
  poly : Form ℤ
  stop : ℕ
  left : List Form.Step
  right : Option RightSpan

def grid (p : Form ℤ) : Grid :=
  ⟨if p.weightedMode then 2^1536 else 2^512, 4096*10^10⟩

def coord (i : ℕ) : Fr := ⟨i,4096*10^10⟩

lemma coord_val (i : ℕ) (p : Form ℤ) : (coord i).val = (i:ℝ)/(grid p).scale := by
  unfold coord grid
  rw [Fr.val_mk _ (by decide : 0 < 4096*10^10), Int.cast_natCast]

def Endpoint.covers (m0 m1 : Fr) (e : Endpoint) :=
  let G := grid e.poly
  decide (0 < e.stop) && e.poly.cover G e.stop 0 e.left &&
  match e.right with
  | none => Fr.le m1 ((coord e.stop)^3)
  | some r => decide (r.start < r.stop) && Fr.le m1 ((coord r.stop)^3) &&
      skip (coord e.stop) m0 && skip (coord r.start) m0 &&
      e.poly.cover G r.stop r.start r.steps

theorem Endpoint.bound {m0 m1 : Fr} {e : Endpoint} (h : e.covers m0 m1 = true)
    {x : ℝ} (hx : 0 < x) (hx₃ : x^3 ≤ m1.val) (hm : m0.val ≤ x^3+√(1-x^2)^3) :
    (e.poly.frac (grid e.poly) |>.map Fr.val).ValidAt x := by
  let G := grid e.poly
  have hG : 0 < G.scale := by change 0 < 4096*10^10; decide
  rw [Form.val_map _ hG]
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hc⟩,hr⟩ := h
  have hp (i : ℕ) : 0 ≤ (coord i).val := by rw [coord_val i e.poly]; positivity
  have hupper (i : ℕ) (hh : m1.le ((coord i)^3) = true) : x ≤ (coord i).val := by
    rw [Fr.le_iff,Fr.val_pow] at hh
    exact le_of_not_gt (fun ht => not_lt_of_ge (hx₃.trans hh) (pow_lt_pow_left₀ ht (hp i) (by decide)))
  have hleft (h : x ≤ (coord e.stop).val) : (e.poly.real G).ValidAt x := by
    rw [coord_val _ e.poly] at h
    exact Form.cover_sound hG hl hc x ⟨by simpa using hx.le,h⟩
  cases he : e.right with
  | none =>
    simp only [he] at hr
    exact hleft (hupper _ hr)
  | some r =>
    simp only [he, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨hr,hb⟩,ha⟩,ha'⟩,hc'⟩ := hr
    rcases le_or_gt x (coord e.stop).val with h|h
    · exact hleft h
    rcases le_or_gt (coord r.start).val x with h'|h'
    · have hh := hupper _ hb
      rw [coord_val _ e.poly] at h' hh
      exact Form.cover_sound hG hr hc' x ⟨h',hh⟩
    obtain ⟨_,hlow⟩ := skip_sound (hp _) ha
    obtain ⟨ht,hupp⟩ := skip_sound (hp _) ha'
    exact (not_lt_of_ge (hm.trans (cubes (hp _) ht ⟨h.le,h'.le⟩)) (max_lt hlow hupp)).elim

end SingularValueBounds.LowerSupport
