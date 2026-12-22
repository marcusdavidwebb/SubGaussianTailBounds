import SingularValueBounds.UnitLower.Stability
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The first lower crossing

On a surviving path write `f` for the conditional polynomial before the
new row (with one fewer mean update), and `g` after the new row, both
with the same sign normalization. Then `f - f'` is positive to the left of
the threshold, so `exp(-x) f(x)` decreases strictly there. Where `f` is
positive, `g/f` is bounded below by its limit 1 at minus infinity. Where
`f` is negative, compare to the ratio at the threshold instead.
-/

namespace SubGaussian.UnitLower

open Polynomial Filter Set UpperTails
open scoped Topology

private theorem crossing {f g : ℝ → ℝ} {x : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hp : ∀ y ≤ x, deriv f y < f y)
    (hl : Tendsto (fun y => g y / f y) atBot (𝓝 1))
    (hm : ∀ a b, (∀ y ∈ Icc a b, f y ≠ 0) →
      MonotoneOn (fun y => g y / f y) (Icc a b))
    (hx : 0 < g x) : ∀ y ≤ x, 0 < g y := by
  have ha : StrictAntiOn (fun y => Real.exp (-y) * f y) (Iic x) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _) ((continuous_id.neg.rexp.mul hf.continuous).continuousOn)
    intro y hy
    have hd := ((hasDerivAt_neg y).exp).mul (hf y).hasDerivAt
    simp only [Pi.mul_def] at hd
    change deriv (fun z => Real.exp (-z) * f z) y < 0
    rw [hd.deriv]
    linarith only [mul_lt_mul_of_pos_left (hp y (Set.mem_Iic.mp (interior_subset hy))) (Real.exp_pos (-y))]
  have left (y : ℝ) (hy : y ≤ x) (h : 0 < f y) : f y ≤ g y := by
    apply (one_le_div h).mp
    apply le_of_tendsto hl
    filter_upwards [eventually_le_atBot y] with t ht
    have hn (u : ℝ) (hu : u ∈ Icc t y) : f u ≠ 0 := by
      have h' := ha.antitoneOn (hu.2.trans hy) hy hu.2
      exact (pos_of_mul_pos_right ((mul_pos (Real.exp_pos _) h).trans_le h')
        (Real.exp_pos _).le).ne'
    exact hm t y hn (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have right (y : ℝ) (hy : y ≤ x) (h : f y < 0) : 0 < g y := by
    have hn (u : ℝ) (hu : u ∈ Icc y x) : f u < 0 := by
      have h' := ha.antitoneOn hy hu.2 hu.1
      exact neg_of_mul_neg_right (h'.trans_lt
        (mul_neg_of_pos_of_neg (Real.exp_pos _) h)) (Real.exp_pos _).le
    have hmono := hm y x (fun u hu => (hn u hu).ne)
      (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
    have hneg := hmono.trans_lt (div_neg_of_pos_of_neg hx (hn x (right_mem_Icc.mpr hy)))
    simpa using (div_lt_iff_of_neg h).mp hneg
  have bounds (y : ℝ) (hy : y ≤ x) : 0 ≤ g y ∧ f y ≤ g y := by
    rcases lt_trichotomy (f y) 0 with h | h | h
    · exact ⟨(right y hy h).le, h.le.trans (right y hy h).le⟩
    · suffices hh : 0 ≤ g y from ⟨hh, h.trans_le hh⟩
      apply ge_of_tendsto ((hg y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto g (𝓝[<] y) _)
      filter_upwards [self_mem_nhdsWithin] with z (hz : z < y)
      have hz' := ha (hz.le.trans hy) hy hz
      simp only [h, mul_zero] at hz'
      have hp' := pos_of_mul_pos_right hz' (Real.exp_pos _).le
      exact hp'.le.trans (left z (hz.le.trans hy) hp')
    · exact ⟨h.le.trans (left y hy h), left y hy h⟩
  intro y hy
  rcases hy.eq_or_lt with rfl | hy
  · exact hx
  refine (bounds y hy.le).1.lt_of_ne ?_
  intro he
  have hf0 : f y = 0 := by
    refine le_antisymm ((bounds y hy.le).2.trans_eq he.symm) (le_of_not_gt ?_)
    intro h
    exact (right y hy.le h).ne he
  -- A common zero would give local minima of both g and g-f, forcing f' = 0.
  have hm₁ : IsLocalMin g y := by
    filter_upwards [Iic_mem_nhds hy] with z hz
    exact he.ge.trans (bounds z hz).1
  have hm₂ : IsLocalMin (fun z => g z - f z) y := by
    filter_upwards [Iic_mem_nhds hy] with z hz
    change g y - f y ≤ g z - f z
    rw [hf0, ← he, sub_zero]
    exact sub_nonneg.mpr (bounds z hz).2
  have hder := hm₂.hasDerivAt_eq_zero ((hg y).hasDerivAt.sub (hf y).hasDerivAt)
  linarith [hm₁.deriv_eq_zero, hp y hy.le]

private lemma evolve_monic (p : ℝ[X]) (hp : p.Monic) (k : ℕ) :
    (evolve k p).Monic ∧ (evolve k p).degree = p.degree := by
  induction k with
  | zero => exact ⟨hp, rfl⟩
  | succ k ih =>
    have hd := degree_derivative_lt ih.1.ne_zero
    rw [evolve_succ]
    exact ⟨(leadingCoeff_sub_of_degree_lt hd).trans ih.1,
      (degree_sub_eq_left_of_degree_lt hd).trans ih.2⟩

variable {n : ℕ}

/-- A surviving conditional polynomial at the lower edge. -/
def safe (x : ℝ) (k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  B.IsHermitian ∧ ∀ y ≤ x, 0 < (-1 : ℝ)^n * (evolve k B.charpoly).eval y

theorem safe_step {x : ℝ} {k : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : safe x (k+1) B) (v : Fin n → ℝ)
    (hx : 0 < (-1 : ℝ)^n * (evolve k (B + rowGram v).charpoly).eval x) :
    safe x k (B + rowGram v) := by
  let p := evolve k B.charpoly
  let q := evolve k (B + rowGram v).charpoly
  let f := fun y => (-1 : ℝ)^n * p.eval y
  let g := fun y => (-1 : ℝ)^n * q.eval y
  have he : (fun y => g y / f y) = fun y => q.eval y / p.eval y :=
    funext fun _ => mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
  refine ⟨h.1.add (by simp [rowGram, Matrix.IsHermitian]), crossing (f := f) (g := g)
    (fun y => ((p.hasDerivAt y).const_mul _).differentiableAt)
    (fun y => ((q.hasDerivAt y).const_mul _).differentiableAt) ?_ ?_ ?_ hx⟩
  · intro y hy
    have h' := h.2 y hy
    rw [evolve_succ, eval_sub, mul_sub, sub_pos] at h'
    rw [show deriv f y = _ from ((p.hasDerivAt y).const_mul ((-1 : ℝ)^n)).deriv]
    exact h'
  · obtain ⟨hp, dp⟩ := evolve_monic _ B.charpoly_monic k
    obtain ⟨hq, dq⟩ := evolve_monic _ (B + rowGram v).charpoly_monic k
    have hd : q.degree = p.degree := by
      unfold q p
      rw [dp, dq, Matrix.charpoly_degree_eq_dim, Matrix.charpoly_degree_eq_dim]
    rw [he]
    simpa only [hq.leadingCoeff, hp.leadingCoeff, div_one, p, q] using
      q.div_tendsto_atBot_leadingCoeff_div_of_degree_eq p hd
  · intro a b hne
    rw [he]
    apply row_ratio_mono h.1 v k
    intro y hy heq
    apply hne y hy
    exact mul_eq_zero_of_right _ heq

end SubGaussian.UnitLower
