import SingularValueBounds.Lower.Lift

/-!
# Applying a determinant bound to a level test

Each entry selects a checked determinant support. Direct supports give a
constant cap. Other supports give a cap and two residual tests. Only one
entry needs to establish the requested cap for a spectral box.
-/
namespace SingularValueBounds.Lower.Levels
open LowerSupport
noncomputable section

structure Entry where
  index : ℕ
  g : ℕ
  tests : List Test

/-- The parameters held fixed in a spectral cell. -/
structure Domain where
  m0 : ℕ
  m1 : ℕ
  v0 : ℕ
  lo : ℕ
  hi : ℕ
  M : ℕ
  R : ℕ
  b₂ : ℕ
  cap : ℕ
  w : ℕ

def Entry.check (d : Domain) (rs : List Support) (t : Entry) : Bool :=
  match rs[t.index]? with
  | none => false
  | some r =>
    decide (r.m0 = d.m0 ∧ r.m1 = d.m1) &&
    scoreCheck r d.lo d.hi d.v0 d.M t.g &&
    match t.tests with
    | [] => decide (r.ν = 7080000000 ∧ r.d = 0)
    | [x,y] => decide (r.ν = 0) && floorCheck r d.lo d.hi t.g x y
    | _ => false

def Entry.boundsCap (d : Domain) (t : Entry) : Bool :=
  if t.tests.isEmpty then decide (t.g ≤ 10000*d.cap)
  else capOK d.cap t.g d.b₂ d.R

def EntriesValid (d : Domain) (rs : List Support) (ts : List Entry) : Bool :=
  ts.all (Entry.check d rs) && ts.any (Entry.boundsCap d)

/-- The scalar consequences of valid supports for the given row. -/
structure Applies (d : Domain) (rs : List Support) (s e L ρ W : ℝ) : Prop where
  direct : ∀ r ∈ rs, ∀ g, r.m0 = d.m0 → r.m1 = d.m1 →
    scoreCheck r d.lo d.hi d.v0 d.M g → r.ν = 7080000000 → r.d = 0 → e ≤ val g
  residual : ∀ r ∈ rs, ∀ g, r.m0 = d.m0 → r.m1 = d.m1 →
    scoreCheck r d.lo d.hi d.v0 d.M g → r.ν = 0 →
    ∀ f p, floorCheck r d.lo d.hi g f p →
      ∃ η : ℝ, LowerEntropy.Bound e s L (val g) ρ (val d.R) W η ∧
        val g ≤ small f.g ∧ small f.h ≤ 1+val g+1/L-η ∧
        val g+0.071*η ≤ small p.g ∧ small p.h ≤ 1+val g+1/L-0.6*η

variable {d : Domain} {rs : List Support} {s e L ρ : ℝ} {W : ℕ}

theorem Entry.sound (ha : Applies d rs s e L ρ (val W)) (hL : 0 < L)
    (hb : ρ^2 ≤ val d.b₂) (hw : residualOK d.w W d.b₂ d.R)
    {t : Entry} (h : t.check d rs) :
    (t.boundsCap d → scale * e ≤ d.cap) ∧
    ∀ x ∈ t.tests, x.Holds (coord L s) (scale * e) d.w := by
  unfold Entry.check at h
  cases he : rs[t.index]? with
  | none => simp [he] at h
  | some r =>
    have hr := List.mem_of_getElem? he
    simp only [he, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm,hm'⟩,hg⟩,ht⟩ := h
    have hscale := scale_pos
    cases hl : t.tests with
    | nil =>
      simp only [hl,decide_eq_true_eq] at ht
      refine ⟨fun hc => ?_, by simp⟩
      simp only [Entry.boundsCap, hl, List.isEmpty_nil, if_true, decide_eq_true_eq] at hc
      apply (le_div_iff₀' hscale).mp
      change e ≤ small d.cap
      rw [small_eq]
      exact (ha.direct r hr _ hm hm' hg ht.1 ht.2).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num))
    | cons f fs =>
      cases fs with
      | nil => simp [hl] at ht
      | cons p ps =>
        cases ps with
        | cons a b => simp [hl] at ht
        | nil =>
          simp only [hl,Bool.and_eq_true,decide_eq_true_eq] at ht
          obtain ⟨η,hbnd,hf,hf',hp,hp'⟩ := ha.residual r hr _ hm hm' hg ht.1 f p ht.2
          obtain ⟨hf₁,hp₁⟩ := lift_pair hL hb hw hf hf' hp hp' hbnd
          constructor
          · intro hc
            simp only [Entry.boundsCap, hl, List.isEmpty_cons, Bool.false_eq_true,
              if_false] at hc
            exact (le_div_iff₀' hscale).mp (hbnd.mean.trans (cap_sound hb hc))
          · simpa only [hl, List.forall_mem_cons, List.not_mem_nil, false_implies,
              implies_true, and_true] using And.intro hf₁ hp₁

theorem entries_sound (ha : Applies d rs s e L ρ (val W)) (hL : 0 < L)
    (hb : ρ^2 ≤ val d.b₂) (hw : residualOK d.w W d.b₂ d.R)
    {ts : List Entry} (h : EntriesValid d rs ts) :
    scale * e ≤ d.cap ∧ ∀ t ∈ ts.flatMap Entry.tests, t.Holds (coord L s) (scale * e) d.w := by
  simp only [EntriesValid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hv,t,ht,hc⟩ := h
  constructor
  · exact (Entry.sound ha hL hb hw (hv t ht)).1 hc
  · intro x hx
    obtain ⟨a,ha',hx'⟩ := List.mem_flatMap.mp hx
    exact (Entry.sound ha hL hb hw (hv a ha')).2 x hx'

end
end SingularValueBounds.Lower.Levels
