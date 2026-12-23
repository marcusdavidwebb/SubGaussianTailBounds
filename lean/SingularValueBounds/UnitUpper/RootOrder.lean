import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Root and derivative comparisons for the row operators -/

namespace SubGaussian.UpperTails

section CommonPolynomial

open Polynomial Finset

noncomputable section

variable {ι R : Type*} [CommRing R]

/-- Apply the commuting operators 1 − cᵢ ∂, expanding by the set of factors
that contribute a derivative. -/
def weightedSteps (S : Finset ι) (c : ι → R) (p : Polynomial R) : Polynomial R :=
  ∑ J ∈ S.powerset, (∏ i ∈ J, -c i) • derivative^[J.card] p

@[simp] theorem weightedSteps_empty (c : ι → R) (p : Polynomial R) :
    weightedSteps ∅ c p = p := by simp [weightedSteps]

theorem weightedSteps_insert [DecidableEq ι] {i : ι} {S : Finset ι} (hi : i ∉ S)
    (c : ι → R) (p : Polynomial R) :
    weightedSteps (insert i S) c p = weightedSteps S c p - c i • (weightedSteps S c p).derivative := by
  unfold weightedSteps
  rw [sum_powerset_insert hi, map_sum, Finset.smul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun J hJ => ?_)
  have h := notMem_mono (mem_powerset.mp hJ) hi
  rw [prod_insert h, card_insert_of_notMem h, Function.iterate_succ_apply',
    map_smul, neg_mul, neg_smul, mul_smul]

lemma weightedSteps_union [DecidableEq ι] {S T : Finset ι} (h : Disjoint S T)
    (c : ι → R) (p : Polynomial R) :
    weightedSteps (S ∪ T) c p = weightedSteps S c (weightedSteps T c p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, weightedSteps_insert (notMem_union.mpr ⟨hi, h.1⟩), ih h.2,
      weightedSteps_insert hi]

theorem weightedSteps_congr {S : Finset ι} {c d : ι → R} (h : ∀ i ∈ S, c i = d i)
    (p : Polynomial R) : weightedSteps S c p = weightedSteps S d p := by
  unfold weightedSteps
  refine sum_congr rfl fun J hJ => ?_
  rw [prod_congr rfl (show ∀ i ∈ J, -c i = -d i from fun i hi =>
    congrArg Neg.neg (h i (mem_powerset.mp hJ hi)))]

theorem derivative_weightedSteps (S : Finset ι) (c : ι → R) (p : Polynomial R) :
    derivative (weightedSteps S c p) = weightedSteps S c (derivative p) := by
  unfold weightedSteps
  rw [map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [map_smul, ← Function.iterate_succ_apply' (derivative (R := R)), Function.iterate_succ_apply]

theorem weightedSteps_sub (S : Finset ι) (c : ι → R) (p q : Polynomial R) :
    weightedSteps S c (p-q) = weightedSteps S c p - weightedSteps S c q := by
  simp only [weightedSteps, iterate_derivative_sub, smul_sub, sum_sub_distrib]

theorem weightedSteps_smul (S : Finset ι) (c : ι → R) (a : R) (p : Polynomial R) :
    weightedSteps S c (a • p) = a • weightedSteps S c p := by
  simp only [weightedSteps, iterate_derivative_smul, Finset.smul_sum]
  exact sum_congr rfl fun J _ => smul_comm _ _ _

theorem map_weightedSteps {K : Type*} [CommRing K] (φ : R →+* K)
    (S : Finset ι) (c : ι → R) (p : Polynomial R) :
    (weightedSteps S c p).map φ = weightedSteps S (fun i => φ (c i)) (p.map φ) := by
  simp only [weightedSteps, smul_eq_C_mul, Polynomial.map_sum, Polynomial.map_mul,
    map_C, map_prod φ, map_neg φ, iterate_derivative_map]

/-- Vary the parameters along the line c + t v and evaluate the resulting
polynomial in the original variable at x. The variable left free is t. -/
def weightedLine (S : Finset ι) (c v : ι → R) (p : Polynomial R) (x : R) : Polynomial R :=
  (weightedSteps S (fun i => C (c i) + X * C (v i)) (p.map C)).eval (C x)

theorem eval_map_weightedLine {K : Type*} [CommRing K] (φ : R →+* K)
    (S : Finset ι) (c v : ι → R) (p : Polynomial R) (x : R) (t : K) :
    ((weightedLine S c v p x).map φ).eval t =
      (weightedSteps S (fun i => φ (c i) + t * φ (v i)) (p.map φ)).eval (φ x) := by
  let f := eval₂RingHom φ t
  have hf : f.comp C = φ := by ext; simp [f]
  rw [weightedLine, eval_map, ← coe_eval₂RingHom, ← eval_map_apply f,
    map_weightedSteps, Polynomial.map_map, hf]
  simp [f]
  simp_rw [mul_comm t]

theorem eval_weightedLine (S : Finset ι) (c v : ι → R) (p : Polynomial R) (x t : R) :
    (weightedLine S c v p x).eval t =
      (weightedSteps S (fun i => c i + t * v i) p).eval x := by
  simpa using eval_map_weightedLine (RingHom.id R) S c v p x t

end

end CommonPolynomial

section PolynomialStability

open Polynomial Finset
open scoped ComplexConjugate

private def stable (p : Polynomial ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0

private lemma reciprocal_sum {z : ℂ} (hz : 0 ≤ z.im) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, a.im ≤ 0) :
    let u := (s.map fun a => 1/(z-a)).sum
    u.im ≤ 0 ∧ (0 < z.im → u = 0 ∨ u.im < 0) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ht := (ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))).1
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    have h₀ : (1/(z-a)).im ≤ 0 := by
      rw [one_div, Complex.inv_im, Complex.sub_im]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
    refine ⟨add_nonpos h₀ ht, fun h => Or.inr (add_neg_of_neg_of_nonpos ?_ ht)⟩
    have he : z - a ≠ 0 := sub_ne_zero.mpr fun he => by rw [he] at h; linarith
    rw [one_div, Complex.inv_im, Complex.sub_im]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr he)

/-- An upper-half-plane zero of p − c p' would force the logarithmic
derivative to be 1/c, contradicting the sign of its imaginary part.
At a real argument strict negativity of Im c suffices. -/
private lemma stable_eval_step {p : Polynomial ℂ} (hp : stable p)
    {z c : ℂ} (hz : 0 ≤ z.im) (hc : c.im ≤ 0) (hstrict : 0 < z.im ∨ c.im < 0)
    (h : p.eval z ≠ 0) : (p - c • p.derivative).eval z ≠ 0 := by
  intro heq
  rw [eval_sub, smul_eq_C_mul, eval_mul, eval_C, sub_eq_zero] at heq
  have hc₀ : c ≠ 0 := by intro hh; rw [hh, zero_mul] at heq; exact h heq
  have hratio : p.derivative.eval z / p.eval z = c⁻¹ := by
    rw [div_eq_iff h, heq, inv_mul_cancel_left₀ hc₀]
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero h] at hratio
  have hsum := reciprocal_sum hz p.roots (fun a ha => le_of_not_gt fun hpos =>
    hp a hpos (isRoot_of_mem_roots ha))
  dsimp only at hsum
  rw [hratio] at hsum
  rcases hstrict with hpos | hneg
  · have him := (hsum.2 hpos).resolve_left (inv_ne_zero hc₀)
    rw [Complex.inv_im] at him
    exact him.not_ge (div_nonneg (neg_nonneg.mpr hc) (Complex.normSq_nonneg _))
  · have him := hsum.1
    rw [Complex.inv_im] at him
    exact him.not_gt (div_pos (neg_pos.mpr hneg) (Complex.normSq_pos.mpr hc₀))

private lemma stable_step {p : Polynomial ℂ} (hp : stable p) {c : ℂ} (hc : c.im ≤ 0) :
    stable (p - c • p.derivative) :=
  fun z hz => stable_eval_step hp hz.le hc (.inl hz) (hp z hz)

private lemma stable_real {p : Polynomial ℝ} (hp : p.Splits) (hp₀ : p ≠ 0) :
    stable (p.map Complex.ofRealHom) := by
  intro z hz h
  obtain ⟨x, rfl⟩ := hp.mem_range_of_isRoot hp₀ (i := Complex.ofRealHom) h
  simp at hz

private lemma conjugate_root {p : Polynomial ℝ} {z : ℂ}
    (hz : (p.map Complex.ofRealHom).eval z = 0) :
    (p.map Complex.ofRealHom).eval (conj z) = 0 := by
  let f : ℂ →+* ℂ := (starRingEnd ℂ)
  have he : f.comp Complex.ofRealHom = Complex.ofRealHom := by ext; simp [f]
  have h := eval_map_apply (p := p.map Complex.ofRealHom) f z
  rw [Polynomial.map_map, he, hz, map_zero] at h
  exact h

private lemma splits_of_no_lower_zeros {p : Polynomial ℝ}
    (hp : ∀ z : ℂ, z.im < 0 → (p.map Complex.ofRealHom).eval z ≠ 0) : p.Splits := by
  refine Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _) ?_
  intro z hz
  have h : (p.map Complex.ofRealHom).eval z = 0 := isRoot_of_mem_roots hz
  have him : z.im = 0 := le_antisymm
    (le_of_not_gt fun hpos => hp (conj z) (by simpa using hpos) (conjugate_root h))
    (le_of_not_gt fun hneg => hp z hneg h)
  exact ⟨z.re, Complex.ext rfl him.symm⟩

variable {ι : Type*} {S : Finset ι}

theorem weightedSteps_splits (S : Finset ι) (c : ι → ℝ) {p : Polynomial ℝ}
    (hp : p.Splits) (hp₀ : p ≠ 0) : (weightedSteps S c p).Splits := by
  suffices h : stable ((weightedSteps S c p).map Complex.ofRealHom) from
    splits_of_no_lower_zeros (fun z hz hzero => h (conj z) (by simpa using hz)
      (conjugate_root hzero))
  classical
  rw [map_weightedSteps]
  induction S using Finset.induction_on with
  | empty => simpa using stable_real hp hp₀
  | @insert i S hi ih =>
    rw [weightedSteps_insert hi]
    exact stable_step ih (by simp)

private lemma stable_at_real {p : Polynomial ℂ} {x : ℝ} {c : ι → ℂ}
    (hp : stable p) (hx : p.eval (x:ℂ) ≠ 0) (hc : ∀ i ∈ S, (c i).im < 0) :
    stable (weightedSteps S c p) ∧ (weightedSteps S c p).eval (x:ℂ) ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using And.intro hp hx
  | @insert i S hi ih =>
    have hci := hc i (mem_insert_self _ _)
    obtain ⟨hs, he⟩ := ih (fun j hj => hc j (mem_insert_of_mem hj))
    rw [weightedSteps_insert hi]
    exact ⟨stable_step hs hci.le, stable_eval_step hs (by simp) hci.le (.inr hci) he⟩

/-- The polynomial in a nonnegative direction has only real roots.
Apply the fixed factors first. The remaining coefficients all have
strictly negative imaginary part when the parameter is below the real axis. -/
theorem weightedLine_splits (S : Finset ι) (c v : ι → ℝ) {p : Polynomial ℝ} {x : ℝ}
    (hp : p.Splits) (hp₀ : p ≠ 0) (hv : ∀ i ∈ S, 0 ≤ v i)
    (hx : ∀ T ⊆ S, (weightedSteps T c p).eval x ≠ 0) :
    (weightedLine S c v p x).Splits := by
  classical
  let T := S.filter (fun i => v i = 0)
  have ht : T ⊆ S := filter_subset _ _
  have hT := hx T ht
  have hreal := weightedSteps_splits T c hp hp₀
  have hne : weightedSteps T c p ≠ 0 := by intro h; simp [h] at hT
  apply splits_of_no_lower_zeros
  intro z hz
  let μ := fun i => Complex.ofRealHom (c i) + z * Complex.ofRealHom (v i)
  have hc : ∀ i ∈ S \ T, (μ i).im < 0 := by
    intro i hi
    obtain ⟨hiS, hiT⟩ := mem_sdiff.mp hi
    have hvi := lt_of_le_of_ne (hv i hiS) (Ne.symm fun e => hiT (mem_filter.mpr ⟨hiS, e⟩))
    simpa [μ] using mul_neg_of_neg_of_pos hz hvi
  have hxe : ((weightedSteps T c p).map Complex.ofRealHom).eval (x:ℂ) ≠ 0 := by
    rw [show (x:ℂ) = Complex.ofRealHom x from rfl, eval_map_apply]
    exact Complex.ofReal_ne_zero.mpr hT
  have h := (stable_at_real (stable_real hreal hne) hxe hc).2
  have hbase : weightedSteps T μ (p.map Complex.ofRealHom) =
      (weightedSteps T c p).map Complex.ofRealHom := by
    rw [map_weightedSteps]
    exact weightedSteps_congr (fun i hi => by simp [μ, (mem_filter.mp hi).2]) _
  rw [eval_map_weightedLine]
  change (weightedSteps S μ (p.map Complex.ofRealHom)).eval (Complex.ofRealHom x) ≠ 0
  rw [← sdiff_union_of_subset ht, weightedSteps_union disjoint_sdiff_self_left, hbase]
  exact h

end PolynomialStability

section PolynomialOrder

open Polynomial Finset

/-- Positivity on the entire closed ray starting at x. -/
def Above (p : Polynomial ℝ) (x : ℝ) : Prop := ∀ y ≥ x, 0 < p.eval y

noncomputable def logSlope (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  p.derivative.eval x / p.eval x

variable {p : Polynomial ℝ} {x y a b : ℝ}

lemma Above.pos (h : Above p x) : 0 < p.eval x := h x le_rfl

lemma Above.ne_zero (h : Above p x) : p ≠ 0 := by
  intro he
  have := h.pos
  simp [he] at this

private lemma roots_above (s : Multiset ℝ) (hs : ∀ r ∈ s, r < x) :
    let p := (s.map (fun r => X - C r)).prod
    0 < p.eval x ∧ ∀ k : ℕ, 0 ≤ (derivative^[k] p).eval x := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, eval_one]
    refine ⟨one_pos, fun k => ?_⟩
    cases k with
    | zero => simp
    | succ k => simp [Function.iterate_succ_apply]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    obtain ⟨hp, hd⟩ := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    simp only [Multiset.map_cons, Multiset.prod_cons]
    constructor
    · rw [eval_mul, eval_sub, eval_X, eval_C]
      exact mul_pos (sub_pos.mpr ha) hp
    intro k
    rw [sub_mul, mul_comm X, iterate_derivative_sub, iterate_derivative_mul_X,
      iterate_derivative_C_mul, eval_sub, eval_add, eval_mul, eval_X, eval_mul, eval_C,
      eval_smul, nsmul_eq_mul]
    linarith only [mul_nonneg (sub_nonneg.mpr ha.le) (hd k),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hd (k-1))]

lemma Above.derivative_nonneg (h : Above p x) (hp : p.Splits) (k : ℕ) :
    0 ≤ (derivative^[k] p).eval x := by
  have hr : ∀ a ∈ p.roots, a < x :=
    fun a ha => lt_of_not_ge fun hx => (h a hx).ne' (isRoot_of_mem_roots ha)
  obtain ⟨hprod, hk⟩ := roots_above p.roots hr
  have he := h.pos
  rw [hp.eq_prod_roots, eval_mul, eval_C] at he
  have hc := pos_of_mul_pos_left he hprod.le
  rw [hp.eq_prod_roots, iterate_derivative_C_mul, eval_mul, eval_C]
  exact mul_nonneg hc.le (hk k)

/-- The reciprocal sum decreases along the ray. -/
lemma Above.slope_antitone (h : Above p x) (hp : p.Splits) (hxy : x ≤ y) :
    logSlope p y ≤ logSlope p x := by
  have hr : ∀ a ∈ p.roots, a < x :=
    fun a ha => lt_of_not_ge fun hx => (h a hx).ne' (isRoot_of_mem_roots ha)
  rw [logSlope, logSlope, hp.eval_derivative_div_eval_of_ne_zero (h y hxy).ne',
    hp.eval_derivative_div_eval_of_ne_zero h.pos.ne']
  generalize p.roots = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hr a (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (one_div_le_one_div_of_le (sub_pos.mpr ha) (sub_le_sub hxy le_rfl))
      (ih (fun b hb => hr b (Multiset.mem_cons_of_mem hb)))

/-- Multiplying by one linear factor adds a square to the Wronskian. -/
lemma split_wronskian (hp : p.Splits) (x : ℝ) :
    0 ≤ (p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x := by
  rw [hp.eq_prod_roots]
  generalize p.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    generalize C p.leadingCoeff * _ = q at *
    simp only [derivative_mul, derivative_X_sub_C, one_mul, map_add, eval_add, eval_mul,
      eval_sub, eval_X, eval_C]
    linarith only [sq_nonneg (q.eval x), mul_nonneg (sq_nonneg (x-a)) ih]

/-- Positive coefficients move the largest root to the right. Undoing
the operator adds nonnegative higher derivatives to the polynomial. -/
lemma Above.remove (h : Above (p - a • p.derivative) x) (hs : (p - a • p.derivative).Splits)
    (ha : 0 ≤ a) : Above p x := by
  intro y hy
  have h' : Above (p - a • p.derivative) y := fun t ht => h t (hy.trans ht)
  have hd (k : ℕ) : 0 ≤ (derivative^[k] p).eval y - a * (derivative^[k+1] p).eval y := by
    have hk := h'.derivative_nonneg hs k
    rw [iterate_derivative_sub, iterate_derivative_smul, eval_sub, eval_smul,
      smul_eq_mul, ← Function.iterate_succ_apply (derivative (R := ℝ))] at hk
    exact hk
  have h₁ : 0 ≤ p.derivative.eval y := by
    suffices ∀ k ≤ p.natDegree + 1, 0 ≤ (derivative^[k] p).eval y from this 1 (by omega)
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => rw [iterate_derivative_eq_zero (Nat.lt_succ_self _), eval_zero]
    | of_succ k _ ih => exact le_trans (mul_nonneg ha ih) (sub_nonneg.mp (hd k))
  have hv := h'.pos
  rw [eval_sub, eval_smul, smul_eq_mul] at hv
  exact (mul_nonneg ha h₁).trans_lt (sub_pos.mp hv)

/-- Positivity at the endpoint is enough for a new nonnegative factor. -/
lemma Above.add_step (h : Above p x) (hp : p.Splits) (ha : 0 ≤ a)
    (hval : 0 < (p - a • p.derivative).eval x) : Above (p - a • p.derivative) x := by
  have h₀ : a * logSlope p x < 1 := by
    rw [logSlope, ← mul_div_assoc, div_lt_one h.pos]
    simpa only [eval_sub, eval_smul, smul_eq_mul, sub_pos] using hval
  intro y hy
  have h₁ := (mul_le_mul_of_nonneg_left (h.slope_antitone hp hy) ha).trans_lt h₀
  rw [logSlope, ← mul_div_assoc, div_lt_one (h y hy)] at h₁
  rwa [eval_sub, eval_smul, smul_eq_mul, sub_pos]

lemma step_splits (hp : p.Splits) (a : ℝ) : (p - a • p.derivative).Splits := by
  by_cases hp₀ : p = 0
  · simp [hp₀]
  have h := weightedSteps_splits ({()} : Finset Unit) (fun _ => a) hp hp₀
  rwa [show ({()} : Finset Unit) = insert () ∅ from rfl,
    weightedSteps_insert (notMem_empty _), weightedSteps_empty] at h

private lemma lower_step (hp : p.Splits) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : Above (p - b • p.derivative) x) :
    Above (p - a • p.derivative) x ∧
      logSlope (p - a • p.derivative) x ≤ logSlope (p - b • p.derivative) x := by
  have h₀ := h.remove (step_splits hp b) (ha.trans hab)
  have h₁ : Above (p - a • p.derivative) x := by
    apply h₀.add_step hp ha
    have hd : 0 ≤ p.derivative.eval x := h₀.derivative_nonneg hp 1
    refine h.pos.trans_le ?_
    simp only [eval_sub, eval_smul, smul_eq_mul]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hab hd) _
  refine ⟨h₁, ?_⟩
  rw [logSlope, logSlope, div_le_div_iff₀ h₁.pos h.pos]
  simp only [map_sub, map_smul, eval_sub, eval_smul, smul_eq_mul]
  linarith only [mul_nonneg (sub_nonneg.mpr hab) (split_wronskian hp x)]

variable {ι : Type*} {S : Finset ι} {c d : ι → ℝ}

lemma weightedSteps_insert_seed [DecidableEq ι] {i : ι} (hi : i ∉ S)
    (c : ι → ℝ) (p : Polynomial ℝ) :
    weightedSteps (insert i S) c p = weightedSteps S c (p - c i • p.derivative) := by
  rw [weightedSteps_insert hi, derivative_weightedSteps, weightedSteps_sub, weightedSteps_smul]

/-- Decreasing any set of nonnegative parameters preserves the root bound
and decreases the logarithmic derivative. -/
theorem weightedSteps_lower (hp : p.Splits) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hcd : ∀ i ∈ S, c i ≤ d i) (h : Above (weightedSteps S d p) x) :
    Above (weightedSteps S c p) x ∧
      logSlope (weightedSteps S c p) x ≤ logSlope (weightedSteps S d p) x := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty => simpa using h
  | @insert i S hi ih =>
    have hp₀ : p ≠ 0 := by
      intro he
      apply h.ne_zero
      simp [he, weightedSteps]
    rw [weightedSteps_insert hi] at h
    obtain ⟨h₀, h₁⟩ := lower_step (weightedSteps_splits S d hp hp₀)
      (hc i (mem_insert_self _ _)) (hcd i (mem_insert_self _ _)) h
    have he : weightedSteps S d p - c i • derivative (weightedSteps S d p) =
        weightedSteps S d (p - c i • p.derivative) := by
      rw [derivative_weightedSteps, weightedSteps_sub, weightedSteps_smul]
    rw [he] at h₀ h₁
    obtain ⟨hg, hle⟩ := ih (step_splits hp (c i)) (fun j hj => hc j (mem_insert_of_mem hj))
      (fun j hj => hcd j (mem_insert_of_mem hj)) h₀
    rw [weightedSteps_insert_seed hi c, weightedSteps_insert hi d]
    exact ⟨hg, hle.trans h₁⟩

end PolynomialOrder

section ParameterOrder

open Finset Polynomial

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι}
  {c d : ι → ℝ} {p : Polynomial ℝ} {x : ℝ}

/-- Negative logarithmic derivative with respect to one coefficient. -/
noncomputable def parameterSlope (S : Finset ι) (c : ι → ℝ) (p : Polynomial ℝ)
    (x : ℝ) (i : ι) : ℝ :=
  (weightedSteps (S.erase i) c p).derivative.eval x / (weightedSteps S c p).eval x

lemma weightedSteps_erase (hi : i ∈ S) (c : ι → ℝ) (p : Polynomial ℝ) :
    weightedSteps S c p =
      weightedSteps (S.erase i) c p - c i • (weightedSteps (S.erase i) c p).derivative :=
  (congrArg (fun T => weightedSteps T c p) (insert_erase hi).symm).trans
    (weightedSteps_insert (notMem_erase i S) c p)

lemma above_erase (hi : i ∈ S) (hp : p.Splits) (hc : 0 ≤ c i)
    (h : Above (weightedSteps S c p) x) : Above (weightedSteps (S.erase i) c p) x := by
  have hp₀ : p ≠ 0 := by intro he; apply h.ne_zero; simp [he, weightedSteps]
  have hs := weightedSteps_splits S c hp hp₀
  rw [weightedSteps_erase hi] at h hs
  exact h.remove hs hc

lemma above_update (hi : i ∈ S) (hp : p.Splits) (hc : 0 ≤ c i)
    (h : Above (weightedSteps S c p) x) (hd : 0 ≤ d i)
    (he : ∀ j ∈ S.erase i, d j = c j) (hpos : 0 < (weightedSteps S d p).eval x) :
    Above (weightedSteps S d p) x := by
  have hp₀ : p ≠ 0 := by intro he; apply h.ne_zero; simp [he, weightedSteps]
  rw [weightedSteps_erase hi, weightedSteps_congr he p] at hpos ⊢
  exact (above_erase hi hp hc h).add_step
    (weightedSteps_splits _ c hp hp₀) hd hpos

lemma parameterSlope_update (hi : i ∈ S) (h : Above (weightedSteps S c p) x)
    (he : ∀ j ∈ S.erase i, d j = c j) :
    (weightedSteps S d p).eval x = (weightedSteps S c p).eval x *
      (1 + (c i - d i) * parameterSlope S c p x i) := by
  unfold parameterSlope
  rw [mul_add, mul_one, mul_left_comm _ (c i - d i), mul_div_cancel₀ _ h.pos.ne',
    weightedSteps_erase hi d, weightedSteps_erase hi c, weightedSteps_congr he p,
    eval_sub, eval_sub, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Decreasing the other parameters decreases each logarithmic derivative.
The effect of the parameter itself follows from affinity. -/
theorem parameterSlope_mono (hi : i ∈ S) (hp : p.Splits)
    (hc : ∀ j ∈ S, 0 ≤ c j) (hcd : ∀ j ∈ S, c j ≤ d j)
    (h : Above (weightedSteps S d p) x) :
    0 ≤ parameterSlope S c p x i ∧ parameterSlope S c p x i ≤ parameterSlope S d p x i := by
  have hp₀ : p ≠ 0 := by intro he; apply h.ne_zero; simp [he, weightedSteps]
  have h₀ := (weightedSteps_lower hp hc hcd h).1
  have h₁ := above_erase hi hp (hc i hi) h₀
  have h₂ := above_erase hi hp ((hc i hi).trans (hcd i hi)) h
  have hd₁ : 0 ≤ (weightedSteps (S.erase i) c p).derivative.eval x :=
    h₁.derivative_nonneg (weightedSteps_splits _ c hp hp₀) 1
  have hd₂ : 0 ≤ (weightedSteps (S.erase i) d p).derivative.eval x :=
    h₂.derivative_nonneg (weightedSteps_splits _ d hp hp₀) 1
  have hl := (weightedSteps_lower hp
    (fun j hj => hc j (mem_of_mem_erase hj))
    (fun j hj => hcd j (mem_of_mem_erase hj)) h₂).2
  rw [logSlope, logSlope, div_le_div_iff₀ h₁.pos h₂.pos] at hl
  refine ⟨div_nonneg hd₁ h₀.pos.le, ?_⟩
  rw [parameterSlope, parameterSlope, div_le_div_iff₀ h₀.pos h.pos,
    weightedSteps_erase hi c, weightedSteps_erase hi d,
    eval_sub, eval_sub, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul]
  linarith only [hl, mul_le_mul_of_nonneg_right (hcd i hi) (mul_nonneg hd₁ hd₂)]

/-- If positivity is known at the endpoint throughout a box, no root can
cross as the parameters move to the upper corner. -/
theorem above_box (hp : p.Splits) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hcd : ∀ i ∈ S, c i ≤ d i) (h : Above (weightedSteps S c p) x)
    (hpos : ∀ a : ι → ℝ, (∀ i ∈ S, c i ≤ a i ∧ a i ≤ d i) →
      0 < (weightedSteps S a p).eval x) :
    Above (weightedSteps S d p) x := by
  let a := fun T : Finset ι => fun i => if i ∈ T then d i else c i
  have ha (T : Finset ι) (i : ι) (hi : i ∈ S) : c i ≤ a T i ∧ a T i ≤ d i := by
    unfold a
    split <;> simp [hcd i hi]
  have hb : ∀ T ⊆ S, Above (weightedSteps S (a T) p) x := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa [a] using h
    | @insert i T hi ih =>
      intro ht
      obtain ⟨hiS, htS⟩ := insert_subset_iff.mp ht
      refine above_update hiS hp ((hc i hiS).trans (ha T i hiS).1) (ih htS)
        ((hc i hiS).trans (ha _ i hiS).1) ?_ (hpos _ (ha (insert i T)))
      intro j hj
      simp [a, (mem_erase.mp hj).1]
  rw [← weightedSteps_congr (c := a S) (d := d) (fun i hi => by simp [a, hi]) p]
  exact hb S (Subset.refl _)

/-- The same downward perturbation gives at least as large a relative
increase when starting at the larger parameter vector. -/
theorem parameter_drop_compare (hp : p.Splits) {v : ι → ℝ} (hv : ∀ i ∈ S, 0 ≤ v i)
    (hvc : ∀ i ∈ S, v i ≤ c i) (hcd : ∀ i ∈ S, c i ≤ d i)
    (h : Above (weightedSteps S d p) x) :
    (weightedSteps S (fun i => c i - v i) p).eval x / (weightedSteps S c p).eval x ≤
      (weightedSteps S (fun i => d i - v i) p).eval x / (weightedSteps S d p).eval x := by
  let a := fun (T : Finset ι) (b : ι → ℝ) i => b i - if i ∈ T then v i else 0
  have h₀ (T : Finset ι) (i : ι) (hi : i ∈ S) : 0 ≤ a T c i := by
    apply sub_nonneg.mpr
    split
    · exact hvc i hi
    · exact (hv i hi).trans (hvc i hi)
  have h₁ (T : Finset ι) (i : ι) (hi : i ∈ S) : a T c i ≤ a T d i :=
    sub_le_sub (hcd i hi) le_rfl
  have h₂ (T : Finset ι) (i : ι) (hi : i ∈ S) : a T d i ≤ d i := by
    apply sub_le_self
    split
    · exact hv i hi
    · exact le_rfl
  have ht (T : Finset ι) : Above (weightedSteps S (a T d) p) x :=
    (weightedSteps_lower hp (fun i hi => (h₀ T i hi).trans (h₁ T i hi)) (h₂ T) h).1
  have hc := (weightedSteps_lower hp (fun i hi => (hv i hi).trans (hvc i hi)) hcd h).1
  have hb : ∀ T ⊆ S,
      (weightedSteps S (a T c) p).eval x / (weightedSteps S c p).eval x ≤
      (weightedSteps S (a T d) p).eval x / (weightedSteps S d p).eval x := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [a, hc.pos.ne', h.pos.ne']
    | @insert i T hi ih =>
      intro hs
      obtain ⟨hiS, hTS⟩ := insert_subset_iff.mp hs
      have he (b : ι → ℝ) (j : ι) (hj : j ∈ S.erase i) : a (insert i T) b j = a T b j := by
        simp [a, (mem_erase.mp hj).1]
      have hg := (weightedSteps_lower hp (h₀ T) (h₁ T) (ht T)).1
      have hder := parameterSlope_mono hiS hp (h₀ T) (h₁ T) (ht T)
      have hsub (b : ι → ℝ) : a T b i - a (insert i T) b i = v i := by simp [a, hi]
      rw [parameterSlope_update hiS hg (he c), parameterSlope_update hiS (ht T) (he d),
        hsub, hsub, mul_div_right_comm, mul_div_right_comm _ _ ((weightedSteps S d p).eval x)]
      have hvi := hv i hiS
      exact mul_le_mul (ih hTS) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hder.2 hvi))
        (add_nonneg zero_le_one (mul_nonneg hvi hder.1)) (div_nonneg (ht T).pos.le h.pos.le)
  have he (b : ι → ℝ) : weightedSteps S (fun i => b i - v i) p = weightedSteps S (a S b) p :=
    weightedSteps_congr (fun i hi => by simp [a, hi]) _
  rw [he c, he d]
  exact hb S (Subset.refl _)

end ParameterOrder

section ParameterMixed

open Polynomial Finset

variable {x : ℝ}

private lemma deriv_linear (q : Polynomial ℝ) (r x : ℝ) (j : ℕ) :
    (derivative^[j] ((X-C r)*q)).eval x =
      (x-r)*(derivative^[j] q).eval x + j*(derivative^[j-1] q).eval x := by
  rw [sub_mul, mul_comm X, iterate_derivative_sub, iterate_derivative_mul_X,
    iterate_derivative_C_mul, eval_sub, eval_add, eval_mul, eval_X, eval_mul, eval_C,
    eval_smul, nsmul_eq_mul]
  ring

/-- For a product of factors with all roots below x, every derivative
is nonnegative and differentiation lowers the logarithmic derivative. -/
private lemma compare_product (s : Multiset ℝ) (hs : ∀ a ∈ s, a < x) :
    let D := fun j : ℕ => (derivative^[j] (s.map (fun a => X-C a)).prod).eval x
    (∀ j, 0 ≤ D j) ∧ ∀ j, D (j+1) * D 0 ≤ D j * D 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    constructor <;> intro j
    · cases j <;> simp [Function.iterate_succ_apply]
    · simp [Function.iterate_succ_apply]
  | cons r s ih =>
    obtain ⟨hp, hd⟩ := ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha))
    have h := sub_pos.mpr (hs r (Multiset.mem_cons_self _ _))
    simp only [Multiset.map_cons, Multiset.prod_cons, deriv_linear]
    constructor
    · intro j
      exact add_nonneg (mul_nonneg h.le (hp _)) (mul_nonneg (Nat.cast_nonneg _) (hp _))
    · intro j
      cases j with
      | zero => simp [mul_comm]
      | succ j =>
        have h₁ := mul_le_mul_of_nonneg_left (hd (j+1)) (sq_nonneg (x-r))
        have h₂ := mul_le_mul_of_nonneg_left (hd j)
          (show 0 ≤ ((j:ℝ)+1)*(x-r) by positivity)
        have h₃ := mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (mul_nonneg (hp j) (hp 0))
        simp only [Nat.add_sub_cancel, Nat.cast_zero, Nat.cast_succ,
          Nat.reduceSub, zero_mul, add_zero] at *
        linarith only [h₁, h₂, h₃]

theorem derivative_comparison {p : Polynomial ℝ} (hp : p.Splits) (h : Above p x) (k : ℕ) :
    (derivative^[k+1] p).eval x * p.eval x ≤ (derivative^[k] p).eval x * p.derivative.eval x := by
  have hr : ∀ a ∈ p.roots, a < x :=
    fun a ha => lt_of_not_ge fun hx => (h a hx).ne' (isRoot_of_mem_roots ha)
  have hq := (compare_product p.roots hr).2 k
  rw [hp.eq_prod_roots, iterate_derivative_C_mul, iterate_derivative_C_mul, derivative_C_mul,
    eval_mul, eval_mul, eval_mul, eval_mul, eval_C]
  simp only [Function.iterate_zero_apply, Function.iterate_one] at hq
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg p.leadingCoeff)]

variable {ι : Type*} [DecidableEq ι] {T S J : Finset ι} {i : ι}
  {c : ι → ℝ} {p : Polynomial ℝ}

private lemma weightedSteps_inter (S T : Finset ι) (c : ι → ℝ) (p : Polynomial ℝ) :
    weightedSteps S (fun i => if i ∈ T then c i else 0) p = weightedSteps (S ∩ T) c p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [weightedSteps_insert hi, ih]
    by_cases h : i ∈ T
    · have he : insert i S ∩ T = insert i (S ∩ T) := by ext; simp; grind
      rw [if_pos h, he, weightedSteps_insert (notMem_mono inter_subset_left hi)]
    · have he : insert i S ∩ T = S ∩ T := by ext; simp; grind
      rw [if_neg h, he, zero_smul, sub_zero]

theorem above_subset (hp : p.Splits) (hc : ∀ i ∈ S, 0 ≤ c i)
    (h : Above (weightedSteps S c p) x) (ht : T ⊆ S) :
    Above (weightedSteps T c p) x ∧ ∀ i ∈ T,
      parameterSlope T c p x i ≤ parameterSlope S c p x i := by
  let d := fun i => if i ∈ T then c i else 0
  have hd (i : ι) (hi : i ∈ S) : 0 ≤ d i := by unfold d; split <;> simp [hc i hi]
  have hdc (i : ι) (hi : i ∈ S) : d i ≤ c i := by unfold d; split <;> simp [hc i hi]
  have he : weightedSteps S d p = weightedSteps T c p := by
    unfold d
    rw [weightedSteps_inter, inter_eq_right.mpr ht]
  refine ⟨he ▸ (weightedSteps_lower hp hd hdc h).1, fun i hi => ?_⟩
  have hle := (parameterSlope_mono (ht hi) hp hd hdc h).2
  rw [parameterSlope, he] at hle
  have hei : S.erase i ∩ T = T.erase i := by ext j; simp; grind
  unfold d at hle
  rw [weightedSteps_inter, hei] at hle
  exact hle

/-- Each mixed derivative in distinct parameters is bounded by the
product of their first logarithmic derivatives times the polynomial. -/
theorem parameter_mixed (hp : p.Splits) (hc : ∀ i ∈ S, 0 ≤ c i)
    (h : Above (weightedSteps S c p) x) (hJ : J ⊆ S) :
    let F := weightedSteps (S \ J) c p
    0 ≤ (derivative^[J.card] F).eval x ∧
      (derivative^[J.card] F).eval x ≤
        (weightedSteps S c p).eval x * ∏ i ∈ J, parameterSlope S c p x i := by
  have hp₀ : p ≠ 0 := by intro he; apply h.ne_zero; simp [he, weightedSteps]
  have hsub (T : Finset ι) : Above (weightedSteps (S \ T) c p) x :=
    (above_subset hp hc h sdiff_subset).1
  induction J using Finset.induction_on with
  | empty => simp [h.pos.le]
  | @insert i J hi ih =>
    obtain ⟨hiS, hJS⟩ := insert_subset_iff.mp hJ
    obtain ⟨hnn, hi'⟩ := ih hJS
    let T := S \ J
    let F := weightedSteps (T.erase i) c p
    have hT : i ∈ T := mem_sdiff.mpr ⟨hiS, hi⟩
    have he : S \ insert i J = T.erase i := by ext; simp [T]; grind
    have hF : Above F x := by unfold F; rw [← he]; exact hsub _
    have hFs : F.Splits := weightedSteps_splits _ _ hp hp₀
    have hsl := (above_subset hp hc h (show T ⊆ S from sdiff_subset)).2 i hT
    have hs₀ := (parameterSlope_mono hiS hp hc (fun _ _ => le_rfl) h).1
    rw [he, card_insert_of_notMem hi, prod_insert hi]
    refine ⟨hF.derivative_nonneg hFs _, ?_⟩
    calc
      _ ≤ (derivative^[J.card] (weightedSteps T c p)).eval x * parameterSlope T c p x i := by
        rw [parameterSlope, ← mul_div_assoc, le_div_iff₀ (hsub J).pos]
        rw [weightedSteps_erase hT, iterate_derivative_sub, iterate_derivative_smul,
          ← Function.iterate_succ_apply (derivative (R := ℝ)), eval_sub, eval_sub,
          eval_smul, eval_smul, smul_eq_mul, smul_eq_mul]
        have hder := derivative_comparison hFs hF J.card
        unfold F at hder
        linarith only [hder]
      _ ≤ (derivative^[J.card] (weightedSteps T c p)).eval x * parameterSlope S c p x i :=
        mul_le_mul_of_nonneg_left hsl hnn
      _ ≤ _ := by
        rw [mul_left_comm _ (parameterSlope S c p x i), mul_comm (parameterSlope S c p x i)]
        exact mul_le_mul_of_nonneg_right hi' hs₀

end ParameterMixed

section RootFactors

open Finset Polynomial

variable {ι : Type*}

/-- The coefficients of a product of factors 1 − t vᵢ. -/
noncomputable def elemCoeff (S : Finset ι) (v : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ T ∈ S.powersetCard j, ∏ i ∈ T, -v i

@[simp] lemma elemCoeff_zero (S : Finset ι) (v : ι → ℝ) : elemCoeff S v 0 = 1 := by
  simp [elemCoeff]

lemma elemCoeff_one (S : Finset ι) (v : ι → ℝ) : elemCoeff S v 1 = -(∑ i ∈ S, v i) := by
  simp [elemCoeff, powersetCard_one]

private lemma coeff_product (S : Finset ι) (v : ι → ℝ) (j : ℕ) :
    (∏ i ∈ S, (1 + C (-v i) * X)).coeff j = elemCoeff S v j := by
  rw [prod_one_add, finsetSum_coeff]
  simp only [prod_mul_distrib, prod_const, ← map_prod C, coeff_C_mul_X_pow]
  rw [← sum_filter]
  have h : S.powerset.filter (fun T => j = T.card) = S.powersetCard j := by
    ext T
    simp [mem_powersetCard, eq_comm]
  rw [h]
  rfl

lemma elemCoeff_two (S : Finset ι) (v : ι → ℝ) :
    2 * elemCoeff S v 2 = (∑ i ∈ S, v i)^2 - ∑ i ∈ S, (v i)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [← coeff_product, coeff_one]
  | @insert i S hi ih =>
    have h : elemCoeff (insert i S) v 2 = elemCoeff S v 2 + -v i * elemCoeff S v 1 := by
      simp only [← coeff_product, prod_insert hi, add_mul, one_mul, coeff_add]
      rw [mul_assoc (C _), coeff_C_mul, coeff_X_mul]
    rw [h, elemCoeff_one, sum_insert hi, sum_insert hi]
    linarith only [ih]

/-- A real-rooted polynomial positive on the nonpositive half-line is a
product of linear factors with positive reciprocal roots. Multiplicities
are retained in the indexing set. -/
theorem positive_factors {p : Polynomial ℝ} (hp : p.Splits) (hpos : ∀ t ≤ 0, 0 < p.eval t) :
    ∃ (l : ℕ) (θ : Fin l → ℝ), (∀ i, 0 < θ i) ∧
      (∀ t, p.eval t = p.eval 0 * ∏ i, (1 - t * θ i)) ∧
      (∀ j, p.coeff j = p.eval 0 * elemCoeff univ θ j) := by
  let roots := p.roots.toList
  let r := fun i : Fin roots.length => roots.get i
  have hr (i : Fin roots.length) : 0 < r i := by
    have hm : r i ∈ p.roots := Multiset.mem_toList.mp (List.get_mem _ _)
    exact lt_of_not_ge fun h => (hpos _ h).ne' (isRoot_of_mem_roots hm)
  let θ := fun i => 1 / r i
  have heval (t : ℝ) : p.eval t = p.leadingCoeff * ∏ i, (t - r i) := by
    rw [hp.eval_eq_prod_roots, ← Multiset.prod_map_toList, ← Fin.prod_ofFn]
    congr 2
    have h : List.ofFn r = roots := List.ofFn_get _
    change roots.map (t - ·) = List.ofFn _
    exact (congrArg (List.map (t - ·)) h.symm).trans List.map_ofFn
  have hprod (t : ℝ) : p.eval t = p.eval 0 * ∏ i, (1 - t * θ i) := by
    rw [heval t, heval 0, mul_assoc, ← prod_mul_distrib]
    refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
    unfold θ
    have hi := hr i
    field_simp
    ring
  refine ⟨_, θ, fun i => one_div_pos.mpr (hr i), hprod, ?_⟩
  have hpoly : p = C (p.eval 0) * ∏ i, (1 + C (-θ i) * X) := by
    apply Polynomial.funext
    intro t
    rw [hprod t, eval_mul, eval_C, eval_prod]
    refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
    rw [eval_add, eval_one, eval_mul, eval_C, eval_X]
    ring
  intro j
  exact (congrArg (fun q : Polynomial ℝ => q.coeff j) hpoly).trans
    (by simp only [coeff_C_mul, coeff_product])

end RootFactors

end SubGaussian.UpperTails
