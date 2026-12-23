import SingularValueBounds.UnitUpper.Stopping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The characteristic pencil at the lower edge

A scalar multiple of the incoming rank-one matrix gives a pencil with no
zeros in the upper half-plane for every parameter in the closed lower
half-plane. This property persists under the mean update. Consequently
the ratio of the updated and unchanged polynomials is increasing on every
real interval avoiding poles.
-/

namespace SubGaussian.UnitLower

open Polynomial UpperTails
open scoped ComplexOrder Topology

noncomputable section

private def Stable (p : ℂ[X]) : Prop := ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0

private lemma sum_poles_ne_one (z : ℂ) (hz : 0 < z.im)
    (s : Multiset ℂ) (hs : ∀ w ∈ s, w.im ≤ 0) :
    (s.map (fun w => 1 / (z - w))).sum ≠ 1 := by
  have aux (t : Multiset ℂ) (ht : ∀ w ∈ t, w.im ≤ 0) :
      t = 0 ∨ ((t.map (fun w => 1 / (z - w))).sum).im < 0 := by
    induction t using Multiset.induction_on with
    | empty => exact .inl rfl
    | @cons a t ih =>
      right
      have ha : 0 < (z-a).im := by
        rw [Complex.sub_im]
        exact sub_pos.mpr ((ht a (by simp)).trans_lt hz)
      have hn : z-a ≠ 0 := by intro h; simp [h] at ha
      have hneg : (1/(z-a)).im < 0 := by
        rw [one_div, Complex.inv_im]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos ha) (Complex.normSq_pos.mpr hn)
      rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
      rcases ih (fun w hw => ht w (by simp [hw])) with rfl | h
      · simpa using hneg
      · exact add_neg hneg h
  rcases aux s hs with rfl | h
  · simp
  · intro he; rw [he] at h; simp at h

private lemma Stable.step {p : ℂ[X]} (hp : Stable p) : Stable (p - derivative p) := by
  intro z hz h
  rw [eval_sub, (IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum (hp z hz),
    ← mul_one (p.eval z), mul_assoc, one_mul, ← mul_sub] at h
  apply sum_poles_ne_one z hz p.roots _ (sub_eq_zero.mp (mul_eq_zero.mp h |>.resolve_left (hp z hz))).symm
  intro w hw
  by_contra! hw'
  exact hp w hw' (Polynomial.isRoot_of_mem_roots hw)

private def pencil (p q : ℝ[X]) (t : ℂ) : ℂ[X] :=
  p.map Complex.ofRealHom + C t * (q.map Complex.ofRealHom - p.map Complex.ofRealHom)

private lemma evolve_stable {p q : ℝ[X]} (t : ℂ) (hp : Stable (pencil p q t)) (k : ℕ) :
    Stable (pencil (evolve k p) (evolve k q) t) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    convert ih.step using 1
    simp only [evolve_succ, pencil, Polynomial.map_sub, map_add,
      derivative_C_mul, derivative_map, map_sub]
    ring

open Matrix in
private lemma stable_matrix {n : ℕ} {B V : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) (hV : V.PosSemidef) {t : ℂ} (ht : t.im ≤ 0) :
    Stable (B + t • V).charpoly := by
  intro z hz he
  rw [eval_charpoly] at he
  obtain ⟨u, hu, hu'⟩ := exists_mulVec_eq_zero_iff.mpr he
  rw [sub_mulVec, sub_eq_zero, show scalar (Fin n) z = z • 1 from
    Algebra.algebraMap_eq_smul_one _, smul_mulVec, one_mulVec, add_mulVec, smul_mulVec] at hu'
  have hquad := congrArg (fun v => (star u ⬝ᵥ v).im) hu'
  change (star u ⬝ᵥ z • u).im = (star u ⬝ᵥ (B *ᵥ u + t • V *ᵥ u)).im at hquad
  have hreal : (star u ⬝ᵥ B *ᵥ u).im = 0 := by
    have h := star_dotProduct u (B *ᵥ u)
    rw [star_mulVec, hB.eq, ← dotProduct_mulVec] at h
    have h' := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at h'
    linarith
  obtain ⟨hr, hi⟩ := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hu)
  obtain ⟨hvr, hvi⟩ := Complex.nonneg_iff.mp (hV.dotProduct_mulVec_nonneg u)
  rw [dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Complex.add_im, Complex.mul_im, Complex.mul_im, hreal, ← hi, ← hvi] at hquad
  linarith [mul_pos hz hr, mul_nonpos_of_nonpos_of_nonneg ht hvr]

open Matrix in
private lemma stable_row {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (v : Fin n → ℝ) {t : ℂ} (ht : t.im ≤ 0) :
    Stable (pencil B.charpoly (B + rowGram v).charpoly t) := by
  let w := Complex.ofRealHom ∘ v
  let H := B.map Complex.ofRealHom
  have hH : H.IsHermitian := hB.map _ (by intro x; simp)
  have hw : (vecMulVec w w).PosSemidef := by
    have hs : star w = w := by ext i; simp [w]
    simpa [hs] using posSemidef_vecMulVec_self_star w
  have hmap : (B + rowGram v).map Complex.ofRealHom = H + vecMulVec w w := by
    ext i j : 2
    simp [H, w, rowGram, vecMulVec_apply]
  convert stable_matrix hH hw ht using 1
  unfold pencil
  rw [← charpoly_map, ← charpoly_map, hmap, ← smul_vecMulVec, charpoly_outer,
      charpoly_outer]
  unfold H
  simp only [Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, map_mul]
  simp only [sub_right_comm, sub_self, zero_sub, mul_neg, ← sub_eq_add_neg,
    Finset.mul_sum, mul_left_comm, mul_assoc]

private lemma ratio_im {p q : ℝ[X]}
    (h : ∀ t : ℂ, t.im ≤ 0 → Stable (pencil p q t))
    {z : ℂ} (hz : 0 < z.im) :
    0 ≤ ((q.map Complex.ofRealHom).eval z / (p.map Complex.ofRealHom).eval z).im := by
  let f := (p.map Complex.ofRealHom).eval z
  let g := (q.map Complex.ofRealHom).eval z
  change 0 ≤ (g / f).im
  by_contra! hn
  have hf : f ≠ 0 := by intro he; simp [he] at hn
  have hgf : g / f - 1 ≠ 0 := by intro he; rw [sub_eq_zero.mp he] at hn; simp at hn
  have ht : (-(g/f - 1)⁻¹).im ≤ 0 := by
    simp only [Complex.neg_im, Complex.inv_im, Complex.sub_im, Complex.one_im, sub_zero]
    exact neg_nonpos.mpr (div_nonneg (by linarith) (Complex.normSq_nonneg _))
  apply h _ ht z hz
  rw [pencil, eval_add, eval_mul, eval_C, eval_sub]
  change f + -(g/f - 1)⁻¹ * (g-f) = 0
  rw [show g-f = (g/f-1)*f by field_simp, ← mul_assoc, neg_mul,
    inv_mul_cancel₀ hgf]
  ring

private lemma real_slope_nonneg {F : ℂ → ℂ} {x a : ℝ}
    (hf : HasDerivAt F (a : ℂ) (x : ℂ)) (h0 : (F x).im = 0)
    (h : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).im) :
    0 ≤ a := by
  let G := fun z : ℂ => -Complex.I * F ((x : ℂ) + z * Complex.I)
  have hd : HasDerivAt G (a : ℂ) ((0 : ℝ) : ℂ) := by
    have hl := ((hasDerivAt_id' ((0 : ℝ) : ℂ)).mul_const Complex.I).const_add (x : ℂ)
    have h' := (hf.comp_of_eq _ hl (by simp)).const_mul (-Complex.I)
    have hs : -(Complex.I * (Complex.I * (a : ℂ))) = a := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    simpa [G, Function.comp_def, mul_comm, mul_left_comm, mul_assoc, hs] using h'
  have ht := hd.real_of_complex.tendsto_slope_zero_right
  rw [Complex.ofReal_re] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  apply mul_nonneg (inv_nonneg.mpr ht.le)
  simpa [G, Complex.mul_re, h0] using h (x + (t : ℂ) * Complex.I) (by simpa using ht)

private lemma ratio_deriv {p q : ℝ[X]}
    (h : ∀ t : ℂ, t.im ≤ 0 → Stable (pencil p q t))
    {x : ℝ} (hx : p.eval x ≠ 0) :
    0 ≤ ((derivative q).eval x * p.eval x - q.eval x * (derivative p).eval x) /
      (p.eval x)^2 := by
  have he (r : ℝ[X]) : (r.map Complex.ofRealHom).eval (x : ℂ) = ((r.eval x : ℝ) : ℂ) :=
    eval_map_apply Complex.ofRealHom x
  apply real_slope_nonneg (F := fun z => (q.map Complex.ofRealHom).eval z /
    (p.map Complex.ofRealHom).eval z) (x := x) _ _ (fun _ => ratio_im h)
  · have hd := ((q.map Complex.ofRealHom).hasDerivAt (x : ℂ)).div
      ((p.map Complex.ofRealHom).hasDerivAt (x : ℂ)) (by simpa [he] using hx)
    simpa only [Pi.div_def, derivative_map, he, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_mul] using hd
  · simp [he, Complex.div_im]

/-- The one-row ratio is increasing even below the uppermost pole,
on each interval avoiding zeros of the original conditional mean. -/
theorem row_ratio_mono {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (v : Fin n → ℝ) (k : ℕ) {a b : ℝ}
    (hp : ∀ x ∈ Set.Icc a b, (evolve k B.charpoly).eval x ≠ 0) :
    MonotoneOn (fun x => (evolve k (B + rowGram v).charpoly).eval x /
      (evolve k B.charpoly).eval x) (Set.Icc a b) := by
  let p := evolve k B.charpoly
  let q := evolve k (B + rowGram v).charpoly
  have derivs (x : ℝ) (hx : x ∈ Set.Icc a b) :=
    (q.hasDerivAt x).div (p.hasDerivAt x) (hp x hx)
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x hx => (derivs x hx).continuousAt.continuousWithinAt)
    (fun x hx => (derivs x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => ratio_deriv (fun t ht => evolve_stable t (stable_row hB v ht) k)
      (hp x (interior_subset hx)))

end
end SubGaussian.UnitLower
