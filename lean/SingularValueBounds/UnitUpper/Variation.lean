import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import SingularValueBounds.UnitUpper.Laguerre
import SingularValueBounds.UnitUpper.Volumes
import SingularValueBounds.Scalar.CauchySchwarz

/-! # Second moment of the derivative and its weighted integral -/

namespace SubGaussian.UpperTails

section Stationary

open NLAlib Finset Real
open scoped Matrix

variable {m n : ℕ} [Nonempty (Fin n)]

private lemma top_gram (B : Matrix (Fin m) (Fin n) ℝ) :
    let d := (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues
    (∀ i, d i ≤ (singularValues B 0)^2) ∧ ∃ i, d i = (singularValues B 0)^2 := by
  intro d
  have h := Matrix.isHermitian_conjTranspose_mul_self B
  obtain ⟨e, he⟩ := h.exists_equiv_eigenvalue_eq
  rw [singularValues_sq]
  constructor
  · exact fun i => (he i).trans_le (h.eigenvalue_le_eigenvalue (Nat.zero_le _) (e i).isLt)
  · let j : Fin (Fintype.card (Fin n)) := ⟨0, Fintype.card_pos⟩
    exact ⟨e.symm j, (he _).trans (by rw [e.apply_symm_apply])⟩

/-- The square of the largest singular value is a zero of the Gram polynomial. -/
theorem gram_root (B : Matrix (Fin m) (Fin n) ℝ) :
    (Bᵀ * B).charpoly.eval ((singularValues B 0)^2) = 0 := by
  obtain ⟨i, hi⟩ := (top_gram B).2
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.isHermitian_conjTranspose_mul_self B).charpoly_eq, Polynomial.eval_prod]
  apply prod_eq_zero (mem_univ i)
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hi]
  exact sub_self _

/-- Bracket the level of the resolvent trace between L + 1/β and L + n/β,
where L is the largest eigenvalue. -/
private lemma stationary_level {d : Fin n → ℝ} {L β : ℝ}
    (hle : ∀ i, d i ≤ L) (heq : ∃ i, d i = L) (hβ : 0 < β) :
    ∃ z : ℝ, L < z ∧ (∑ i, 1 / (β * (z - d i))) = 1 := by
  let a := L + 1 / β
  let b := L + n / β
  let f := fun z : ℝ => ∑ i, 1 / (β * (z - d i))
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr inferInstance
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : L < a := lt_add_of_pos_right _ (by positivity)
  have hab : a ≤ b := by unfold a b; gcongr
  have hc : ContinuousOn f (Set.Icc a b) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.div
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)) ?_
    intro z hz
    exact (mul_pos hβ (sub_pos.mpr ((hle i).trans_lt (ha.trans_le hz.1)))).ne'
  have hf : 1 ≤ f a := by
    obtain ⟨i, hi⟩ := heq
    refine le_trans ?_ (single_le_sum (f := fun j => 1 / (β * (a - d j)))
      (fun j _ => (one_div_pos.mpr (mul_pos hβ (sub_pos.mpr ((hle j).trans_lt ha)))).le)
      (mem_univ i))
    rw [hi]
    unfold a
    field_simp
    linarith
  have hg : f b ≤ 1 := by
    calc
      _ ≤ ∑ _i : Fin n, 1 / (n : ℝ) := by
        apply sum_le_sum
        intro i _
        apply one_div_le_one_div_of_le (by positivity)
        unfold b
        field_simp
        linarith only [mul_le_mul_of_nonneg_left (hle i) hβ.le]
      _ = _ := by simp [sum_const, nsmul_eq_mul, hn.ne']
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hab hc (show 1 ∈ Set.Icc (f b) (f a) from ⟨hg,hf⟩)
  exact ⟨z, ha.trans_le hz.1, he⟩

/-- In an eigenbasis of the Gram matrix, rescale coordinate i by the
square root of β(z − λᵢ). The inverse squared scales are positive weights
summing to one, as required for the weighted Gaussian norm. -/
theorem stationary_matrix (B : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ z : ℝ, (singularValues B 0)^2 < z ∧
      ∃ (u : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ),
        (∀ i, 0 < u i) ∧ (∑ i, u i) = 1 ∧ C.det ≠ 0 ∧
        C.det^2 = β^n * (Bᵀ * B).charpoly.eval z ∧
        (∀ v : Fin n → ℝ, (∑ i, u i * ((C *ᵥ v) i)^2) = ‖WithLp.toLp 2 v‖^2) ∧
        (∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (C *ᵥ v)‖^2 =
          β * (z * ‖WithLp.toLp 2 v‖^2 - ‖WithLp.toLp 2 (B *ᵥ v)‖^2)) := by
  have h := Matrix.isHermitian_conjTranspose_mul_self B
  let d := h.eigenvalues
  obtain ⟨hle, heq⟩ := top_gram B
  obtain ⟨z, hz, hsum⟩ := stationary_level hle heq hβ
  let U := (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ
  let a := fun i => β * (z - d i)
  let C := Matrix.diagonal (fun i => √(a i)) * U
  have ha (i : Fin n) : 0 < a i := mul_pos hβ (sub_pos.mpr ((hle i).trans_lt hz))
  have hU : Uᴴ * U = 1 := by
    unfold U
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self _
  have hH : Bᴴ * B = Uᴴ * Matrix.diagonal d * U := by
    unfold U
    rw [Matrix.conjTranspose_conjTranspose]
    have hs := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hdet : C.det^2 = ∏ i, a i := by
    have hu : U.det^2 = 1 := by
      have hdetU := congrArg Matrix.det hU
      rw [Matrix.det_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.det_transpose, Matrix.det_one, ← sq] at hdetU
      exact hdetU
    unfold C
    rw [Matrix.det_mul, mul_pow, hu, mul_one, Matrix.det_diagonal, ← prod_pow]
    exact prod_congr rfl fun i _ => sq_sqrt (ha i).le
  have hnorm (v : Fin n → ℝ) : (∑ i, ((U *ᵥ v) i)^2) = ‖WithLp.toLp 2 v‖^2 := by
    rw [← EuclideanSpace.norm_toLp_sq_eq_sum_sq]
    have h' := quadForm_conjTranspose_mul_self U v
    rw [hU, quadForm_one] at h'
    exact h'.symm
  have hcoord (v : Fin n → ℝ) (i : Fin n) : ((C *ᵥ v) i)^2 = a i * ((U *ᵥ v) i)^2 := by
    unfold C
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, mul_pow, sq_sqrt (ha i).le]
  refine ⟨z, hz, fun i => 1 / a i, C, fun i => one_div_pos.mpr (ha i), hsum, ?_, ?_, ?_, ?_⟩
  · have hp := (prod_pos (s := univ) fun i _ => ha i)
    rw [← hdet] at hp
    exact fun hzero => by simp [hzero] at hp
  · rw [hdet, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      h.charpoly_eq, Polynomial.eval_prod]
    unfold a
    simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rfl
  · intro v
    rw [← hnorm]
    refine sum_congr rfl fun i _ => ?_
    rw [hcoord, ← mul_assoc, one_div_mul_cancel (ha i).ne', one_mul]
  · intro v
    have hq : ‖WithLp.toLp 2 (B *ᵥ v)‖^2 = ∑ i, d i * ((U *ᵥ v) i)^2 := by
      have hh := quadForm_conjTranspose_mul_self B v
      rw [hH, quadForm_conjTranspose_mul_mul, quadForm_diagonal] at hh
      simp only [norm_eq_abs, sq_abs] at hh
      exact hh.symm
    rw [EuclideanSpace.norm_toLp_sq_eq_sum_sq, hq, ← hnorm, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hcoord]
    unfold a
    ring

end Stationary

section VariationDef

open MeasureTheory Polynomial
open scoped Matrix

/-- The exponentially weighted positive variation of the normalised
characteristic polynomial above the threshold x. -/
noncomputable def variation {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (x w : ℝ) : ℝ :=
  ∫ y in Set.Ici x, Real.exp (-w * (y - x)) *
    max (deriv (fun u => (Bᵀ * B).charpoly.eval u / (evolve m (X^n)).eval u) y) 0

end VariationDef

section WeightedDerivative

open Polynomial Finset Real

/-- For j = k + 2 compare the weight of degree j with the second-degree
weight evaluated at a different point. The induction advances by two. -/
private lemma power_comparison {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (k : ℕ) :
    (k + 2 : ℝ) * (1 - u^4) * u^k ≤ 2 * (1 - u^(2*(k+2))) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    norm_num
    linarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr hu') 3)
      (show 0 ≤ 2 + 3*u + 3*u^2 + 2*u^3 by positivity)]
  | more k ih _ =>
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hu hu' (n := 2)))
      (sub_nonneg.mpr (pow_le_one₀ hu hu' (n := k+2))))
      (sub_nonneg.mpr (pow_le_one₀ hu hu' (n := k+4)))
    push_cast
    apply sub_nonneg.mp
    refine le_trans (add_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) h)
      (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr ih))) ?_
    exact le_of_eq (by ring)

private lemma power_weight {w κ : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hκ : 4/5 ≤ κ) (h₁ : 1 - w ≤ κ) (k : ℕ) :
    ((k : ℝ) + 1)^2 * (1 - w)^2 * w^k ≤ κ^2 := by
  cases k with
  | zero => simpa using pow_le_pow_left₀ (sub_nonneg.mpr hw') h₁ 2
  | succ k =>
    let u := √(√w)
    have hu : 0 ≤ u := sqrt_nonneg _
    have hu' : u ≤ 1 := sqrt_le_one.mpr (sqrt_le_one.mpr hw')
    have he : u^4 = w := by
      rw [show 4 = 2 * 2 by decide, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hw]
    have h := mul_le_mul_of_nonneg_right (power_comparison hu hu' k)
      (pow_nonneg hu (k+2))
    let t := u^(k+2)
    have ht : 0 ≤ t := pow_nonneg hu _
    have ht' : t ≤ 1 := pow_le_one₀ hu hu'
    have hmax : 2 * (1 - t^2) * t ≤ 4/5 := by
      linarith only [ht', mul_nonneg (sq_nonneg (t - 4/7)) (show 0 ≤ t + 8/7 by positivity)]
    rw [mul_comm 2 (k+2), pow_mul] at h
    have hm := h.trans (hmax.trans hκ)
    have hnonneg := sub_nonneg.mpr (pow_le_one₀ hu hu' (n := 4))
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm 2)
    rw [← he]
    push_cast
    exact le_of_eq (by ring)

/-- Transfer the power weight from r² to v = (1 + r²)/2. -/
private lemma weight_transfer {r v κ : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hv : v = (1 + r^2)/2) (hκ : 4/5 ≤ κ) (h₁ : 1 - r^2/v ≤ κ) (j : ℕ) :
    (1-v)^2 * ((j : ℝ) * r^j)^2 ≤ (κ*r)^2 * v * v^j := by
  have hv₀ : 0 < v := by rw [hv]; positivity
  let w := r^2/v
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : w ≤ 1 := (div_le_one hv₀).mpr (by nlinarith)
  have he : w * v = r^2 := div_mul_cancel₀ _ hv₀.ne'
  have he' : 1-v = (1-w)*v := by linarith only [he, hv]
  cases j with
  | zero => simp; positivity
  | succ k =>
    calc
      _ = (((k : ℝ) + 1)^2 * (1-w)^2 * w^k) * (r^2 * v * v^(k+1)) := by
        rw [he', mul_pow ((k+1 : ℕ) : ℝ), ← pow_mul, mul_comm (k+1) 2, pow_mul,
          pow_succ (r^2), ← he, mul_pow w v]
        push_cast
        ring
      _ ≤ κ^2 * (r^2 * v * v^(k+1)) :=
        mul_le_mul_of_nonneg_right (power_weight hw hw' hκ h₁ k) (by positivity)
      _ = _ := by ring

variable {m n : ℕ} {s y : ℝ}

private noncomputable def weightedCoeffSlope (m n j : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ)^j * (n.descFactorial j : ℝ) *
    deriv (fun u : ℝ => (evolve (m - j) (X ^ (n - j))).eval u / (evolve m (X ^ n)).eval u) y

private lemma weightedCoeffSlope_bound (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s)
    (hy : (√m + √n + s)^2 ≤ y) {κ v : ℝ} (hv : v = (1 + edgeRatio m n s^2)/2)
    (hκ : 4/5 ≤ κ) (h₁ : 1 - edgeRatio m n s^2/v ≤ κ)
    {j : ℕ} (hj : j ≤ n) :
    let r := edgeRatio m n s
    let D := √m * √n * (1/r - r)
    D^2 * (1-v)^2 * (weightedCoeffSlope m n j y)^2 ≤
      (κ*r)^2 * v * ((n.descFactorial j : ℝ) / (m.descFactorial j : ℝ) * v^j) := by
  intro r D
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  have hm := hn.trans hnm
  have hD : 0 < D := by
    refine mul_pos (by positivity) (sub_pos.mpr ?_)
    rw [lt_div_iff₀ hr]
    nlinarith
  have hd := (laguerre_deriv_bound hn hnm hj hs hy).2
  rw [le_div_iff₀ hD] at hd
  have hsq := pow_le_pow_left₀ (by positivity) hd 2
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), sq_abs] at hsq
  have h := (mul_le_mul_of_nonneg_left hsq (sq_nonneg (1-v))).trans
    (weight_transfer hr hr' hv hκ h₁ j)
  have hm' : 0 < (m.descFactorial j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hj.trans hnm)
  unfold weightedCoeffSlope
  rw [mul_pow ((-1 : ℝ)^j * _), mul_pow ((-1 : ℝ)^j), ← pow_mul, mul_comm j 2, pow_mul,
    neg_sq, one_pow, one_pow, one_mul, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hm']
  unfold r D
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (n.descFactorial j))]

variable (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) (hy : (√m + √n + s)^2 ≤ y)
  (z : Finset (Fin m) → ℝ) (hz : ∀ T, 0 ≤ z T) (hzero : z ∅ = 1)
  (hw : ∀ T : Finset (Fin m), T.card ≤ n →
    ∑ U ∈ T.powerset, z U ≤ ((n+2).descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ))

include hn hnm hs hy hz hzero hw

private lemma weighted_derivative_aux {κ : ℝ} (hκ : 4/5 ≤ κ)
    (h₁ : 1 - edgeRatio m n s^2 / ((1 + edgeRatio m n s^2)/2) ≤ κ) :
    let r := edgeRatio m n s
    let D := √m * √n * (1/r - r)
    (∑ T ∈ (univ : Finset (Fin m)).powerset.filter (fun T => T.card ≤ n),
      (weightedCoeffSlope m n T.card y)^2 * z T) ≤ (4*κ*r / (D * (1-r^2)^2))^2 := by
  intro r D
  let v := (1 + r^2)/2
  let F := (univ : Finset (Fin m)).powerset.filter (fun T => T.card ≤ n)
  let t := fun T : Finset (Fin m) =>
    (n.descFactorial T.card : ℝ) / (m.descFactorial T.card : ℝ) * v^T.card * z T
  let c := fun T : Finset (Fin m) => (weightedCoeffSlope m n T.card y)^2 * z T
  change (∑ T ∈ F, c T) ≤ _
  have hm := hn.trans hnm
  have hr : 0 < r := (edgeRatio_spec hn hnm hs).1
  have hr' : r < 1 := (edgeRatio_spec hn hnm hs).2.1
  have hv : 0 < v := by unfold v; positivity
  have hv' : v < 1 := by unfold v; nlinarith
  have hD : 0 < D := by
    refine mul_pos (by positivity) (sub_pos.mpr ?_)
    rw [lt_div_iff₀ hr]
    nlinarith
  have hF : ∅ ∈ F := by simp [F]
  have ht₀ : t ∅ = 1 := by simp [t, hzero]
  have hc₀ : c ∅ = 0 := by
    have h := (laguerre_deriv_bound hn hnm (Nat.zero_le n) hs hy).2
    simp at h
    simp [c, weightedCoeffSlope, h]
  have hthin : (1-v)^2 * (∑ T ∈ F, t T) ≤ 1 := thinning hnm hv hv' z hz hw
  rw [← add_sum_erase _ _ hF, ht₀] at hthin
  have ht : (1-v)^2 * (∑ T ∈ F.erase ∅, t T) ≤ v * (2-v) := by linarith only [hthin]
  have hc : D^2 * (1-v)^2 * (∑ T ∈ F.erase ∅, c T) ≤
      (κ*r)^2 * v * (∑ T ∈ F.erase ∅, t T) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun T hT => ?_
    have hj : T.card ≤ n := (mem_filter.mp (mem_of_mem_erase hT)).2
    unfold c t
    rw [← mul_assoc, ← mul_assoc _ _ (z T)]
    exact mul_le_mul_of_nonneg_right (weightedCoeffSlope_bound hn hnm hs hy rfl hκ h₁ hj) (hz T)
  have hv₂ : v^2 * (2-v) ≤ 1 := by
    linarith only [sq_nonneg (1-v), mul_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hv'.le))
      (show 0 ≤ 2-v by linarith)]
  have hb : 1-r^2 = 2 * (1-v) := by unfold v; ring
  have hb₀ : 0 < 1-r^2 := by nlinarith
  rw [← add_sum_erase _ _ hF, hc₀, zero_add, div_pow, le_div_iff₀ (by positivity)]
  calc
    _ = 16 * (1-v)^2 * (D^2 * (1-v)^2 * (∑ T ∈ F.erase ∅, c T)) := by rw [hb]; ring
    _ ≤ 16 * (1-v)^2 * ((κ*r)^2 * v * (∑ T ∈ F.erase ∅, t T)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 16 * (κ*r)^2 * v * ((1-v)^2 * (∑ T ∈ F.erase ∅, t T)) := by ring
    _ ≤ 16 * (κ*r)^2 * v * (v * (2-v)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hv₂ (sq_nonneg (κ*r))]

/-- The weighted derivative estimate for every threshold above the edge. -/
theorem weighted_derivative :
    let r := edgeRatio m n s
    let D := √m * √n * (1/r - r)
    (∑ T ∈ (univ : Finset (Fin m)).powerset.filter (fun T => T.card ≤ n),
      ((-1 : ℝ)^T.card * (n.descFactorial T.card : ℝ) *
        deriv (fun u : ℝ => (evolve (m - T.card) (X ^ (n - T.card))).eval u /
          (evolve m (X ^ n)).eval u) y)^2 * z T) ≤ (4*r / (D * (1-r^2)^2))^2 := by
  simpa only [mul_one, weightedCoeffSlope] using weighted_derivative_aux hn hnm hs hy z hz hzero hw
    (κ := 1) (by norm_num) (sub_le_self _ (by positivity))

/-- When r ≥ 1/3 the degree-one term also permits κ = 4/5. -/
theorem weighted_derivative_sharp (hr : 1/3 ≤ edgeRatio m n s) :
    let r := edgeRatio m n s
    let D := √m * √n * (1/r - r)
    (∑ T ∈ (univ : Finset (Fin m)).powerset.filter (fun T => T.card ≤ n),
      ((-1 : ℝ)^T.card * (n.descFactorial T.card : ℝ) *
        deriv (fun u : ℝ => (evolve (m - T.card) (X ^ (n - T.card))).eval u /
          (evolve m (X ^ n)).eval u) y)^2 * z T) ≤ (4*(4/5)*r / (D * (1-r^2)^2))^2 := by
  refine weighted_derivative_aux hn hnm hs hy z hz hzero hw le_rfl ?_
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  nlinarith

end WeightedDerivative

section DetDerivative

open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped Matrix

variable {m n : ℕ} {Ω : Type*} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s y : ℝ}

/-- The derivative in the spectral parameter, with the sample held fixed. -/
noncomputable def detSlope (A : Ω → Matrix (Fin m) (Fin n) ℝ) (y : ℝ) (ω : Ω) :=
  deriv (fun u => detRatio A u ω) y

noncomputable def coeffSlope (m n j : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ)^j * (n.descFactorial j : ℝ) *
    deriv (fun u => (evolve (m-j) (X^(n-j))).eval u / (evolve m (X^n)).eval u) y

lemma detSlope_expansion (hn : 1 ≤ n) (hnm : n ≤ m)
    (hs : 0 < s) (hy : (√m + √n + s)^2 ≤ y) (ω : Ω) :
    detSlope A y ω =
      ∑ D ∈ (univ : Finset (Fin m)).powerset.filter (fun D => D.card ≤ n),
        coeffSlope m n D.card y * centred (normalVolume A) D ω := by
  unfold detSlope
  let S := (univ : Finset (Fin m)).powerset.filter (fun D => D.card ≤ n)
  let f := fun (D : Finset (Fin m)) (u : ℝ) =>
    ((-1 : ℝ)^D.card * (n.descFactorial D.card : ℝ) *
      ((evolve (m-D.card) (X^(n-D.card))).eval u / (evolve m (X^n)).eval u)) *
        centred (normalVolume A) D ω
  have he : (fun u => detRatio A u ω) = fun u => ∑ D ∈ S, f D u := by
    funext u
    rw [detRatio, centred_expansion hnm, Finset.sum_div]
    refine Finset.sum_congr rfl fun D _ => ?_
    unfold f
    ring
  rw [he]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro D hd
  have hc := (mem_filter.mp hd).2
  exact (((laguerre_deriv_bound hn hnm hc hs hy).1.hasDerivAt).const_mul
    ((-1 : ℝ)^D.card * (n.descFactorial D.card : ℝ))).mul_const _

lemma centred_empty (A : Ω → Matrix (Fin m) (Fin n) ℝ) (ω : Ω) :
    centred (normalVolume A) ∅ ω = 1 := by
  simp [centred, normalVolume, volumeSq]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (hn : 1 ≤ n) (hnm : n ≤ m)
  (hi : iIndepFun (fun i ω => A ω i) μ)
  (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
  (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)

include hn hnm hsg in
lemma detSlope_memLp (hs : 0 < s) (hy : (√m + √n + s)^2 ≤ y) :
    MemLp (detSlope A y) 2 μ := by
  rw [show detSlope A y = _ from funext (detSlope_expansion (A := A) hn hnm hs hy)]
  exact memLp_finsetSum _ fun D hD =>
    (centred_memLp (normalVolume_memLp hsg) (mem_filter.mp hD).2).const_mul _

include hn hnm hi hiso hsg

lemma detSlope_mean (hs : 0 < s) (hy : (√m + √n + s)^2 ≤ y) :
    (∫ ω, detSlope A y ω ∂μ) = 0 := by
  simp_rw [detSlope_expansion hn hnm hs hy]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro D hD
    rw [integral_const_mul]
    by_cases he : D = ∅
    · subst D
      have h0 : coeffSlope m n 0 y = 0 := by
        have hx : (√m + √n)^2 ≤ y :=
          (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hs.le) 2).trans hy
        let q := evolve m (X^n)
        have hp : 0 < q.eval y := (evolve_X_pow_bounds hn hnm le_rfl hx).1
        have hd : HasDerivAt (fun u => q.eval u / q.eval u) 0 y := by
          convert! (q.hasDerivAt y).div (q.hasDerivAt y) hp.ne' using 1
          ring
        change _ * deriv (fun u => q.eval u / q.eval u) y = 0
        rw [hd.deriv, mul_zero]
      rw [card_empty, h0, zero_mul]
    · have ho := centred_orthogonal (normalVolume_memLp hsg) (normalVolume_erase hi hiso hsg)
        (mem_filter.mp hD).2 (by simp) he
      simp only [centred_empty, mul_one] at ho
      rw [ho, mul_zero]
  · exact fun D hD => ((centred_memLp (normalVolume_memLp hsg)
      (mem_filter.mp hD).2).const_mul _).integrable (by norm_num)

/-- The L² bound, including the improvement for r ≥ 1/3. -/
theorem detSlope_second (hs : 0 < s) (hy : (√m + √n + s)^2 ≤ y) :
    let r := edgeRatio m n s
    let D := √m * √n * (1/r - r)
    (∫ ω, (detSlope A y ω)^2 ∂μ) ≤ (4*r / (D * (1-r^2)^2))^2 ∧
      (1/3 ≤ r → (∫ ω, (detSlope A y ω)^2 ∂μ) ≤ (4*(4/5)*r / (D * (1-r^2)^2))^2) := by
  let z := fun D => ∫ ω, centred (normalVolume A) D ω ^ 2 ∂μ
  have hz : ∀ D, 0 ≤ z D := fun _ => integral_nonneg (fun _ => sq_nonneg _)
  have hzero : z ∅ = 1 := by simp [z, centred_empty]
  have hw := normalVolume_memLp hsg
  have hp := normalVolume_erase hi hiso hsg
  have hpartial : ∀ T : Finset (Fin m), T.card ≤ n →
      ∑ D ∈ T.powerset, z D ≤ ((n+2).descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ) := by
    intro T ht
    have h := centred_second hw hp T.powerset
      (fun _ hD => (card_le_card (mem_powerset.mp hD)).trans ht) (fun _ => 1)
    simp only [one_pow, one_mul, ← centred_sum] at h
    exact h.ge.trans (normalVolume_second hi hiso hsg T ht)
  simp_rw [detSlope_expansion hn hnm hs hy]
  rw [centred_second hw hp _ (fun _ hD => (mem_filter.mp hD).2)]
  exact ⟨weighted_derivative hn hnm hs hy z hz hzero hpartial,
    weighted_derivative_sharp hn hnm hs hy z hz hzero hpartial⟩

end DetDerivative

section Variation

open MeasureTheory Polynomial Real
open scoped Matrix

variable {m n : ℕ} {s w : ℝ}

/-- For a fixed sample, the finite expansion and the uniform coefficient
bounds control the derivative on the whole half-line. -/
private lemma uniform_slope (hn : 1 ≤ n) (hnm : n ≤ m)
    (B : Matrix (Fin m) (Fin n) ℝ) (hs : 0 < s) :
    ∃ K : ℝ, ∀ y ≥ (√m + √n + s)^2,
      |deriv (fun u => (Bᵀ * B).charpoly.eval u / (evolve m (X^n)).eval u) y| ≤ K := by
  let r := edgeRatio m n s
  let D := √m * √n * (1/r - r)
  let M := fun j => |(-1 : ℝ)^j * (n.descFactorial j : ℝ)| *
    (j * r^j / D / (√(m.descFactorial j) * √(n.descFactorial j)))
  let A := fun _ : Unit => B
  let S := (Finset.univ : Finset (Fin m)).powerset.filter (fun T => T.card ≤ n)
  refine ⟨∑ T ∈ S, M T.card * |centred (normalVolume A) T ()|, fun y hy => ?_⟩
  change |detSlope A y ()| ≤ _
  rw [detSlope_expansion hn hnm hs hy]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
  have hj : T.card ≤ n := (Finset.mem_filter.mp hT).2
  have hm : 0 < m.descFactorial T.card := Nat.descFactorial_pos.mpr (hj.trans hnm)
  have hn' : 0 < n.descFactorial T.card := Nat.descFactorial_pos.mpr hj
  rw [abs_mul, coeffSlope, abs_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (laguerre_deriv_bound hn hnm hj hs hy).2

/-- The exponentially weighted positive variation is finite sample by sample. -/
theorem variation_integrable (hn : 1 ≤ n) (hnm : n ≤ m)
    (B : Matrix (Fin m) (Fin n) ℝ) (hs : 0 < s) (hw : 0 < w) :
    let x := (√m + √n + s)^2
    IntegrableOn (fun y => exp (-w * (y-x)) *
      max (deriv (fun u => (Bᵀ * B).charpoly.eval u / (evolve m (X^n)).eval u) y) 0)
      (Set.Ici x) := by
  intro x
  obtain ⟨K, hK⟩ := uniform_slope hn hnm B hs
  let f := fun u => (Bᵀ * B).charpoly.eval u / (evolve m (X^n)).eval u
  have hi : IntegrableOn (fun y => exp (-w*y)) (Set.Ici x) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (exp_neg_integrableOn_Ioi x hw)
  refine (hi.mul_const (exp (w*x) * K)).mono_nonneg ?_ ?_ ?_
  · exact ((show Measurable (fun y => exp (-w * (y-x))) by fun_prop).mul
      ((measurable_deriv f).max measurable_const)).aestronglyMeasurable
  · exact ae_of_all _ fun y => mul_nonneg (exp_pos _).le (le_max_right _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    change exp (-w * (y-x)) * max (deriv f y) 0 ≤ exp (-w*y) * (exp (w*x) * K)
    rw [← mul_assoc, ← exp_add, show -w*y + w*x = -w * (y-x) by ring]
    exact mul_le_mul_of_nonneg_left
      ((max_le (le_abs_self _) (abs_nonneg _)).trans (hK y hy)) (exp_pos _).le

private lemma variation_from_zero {x L z : ℝ} {f : ℝ → ℝ}
    (hw : 0 < w) (hx : x ≤ L) (hz : L ≤ z) (hroot : f L = 0)
    (hd : ∀ y ≥ x, DifferentiableAt ℝ f y)
    (hbound : ∃ K : ℝ, ∀ y ≥ x, |deriv f y| ≤ K)
    (hint : IntegrableOn (fun y => exp (-w * (y-x)) * max (deriv f y) 0) (Set.Ici x)) :
    exp (-w * (z-x)) * f z ≤ ∫ y in Set.Ici x, exp (-w * (y-x)) * max (deriv f y) 0 := by
  obtain ⟨K, hK⟩ := hbound
  have hsub : Set.Ioc L z ⊆ Set.Ici x := fun _ hy => hx.trans hy.1.le
  have hi : IntegrableOn (deriv f) (Set.Ioc L z) := by
    refine Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc])
      (measurable_deriv f).aestronglyMeasurable (M := K) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (norm_eq_abs _).trans_le (hK y (hsub hy))
  have hf : (∫ y in Set.Ioc L z, deriv f y) = f z := by
    rw [← intervalIntegral.integral_of_le hz, intervalIntegral.integral_deriv_eq_sub, hroot, sub_zero]
    · rw [Set.uIcc_of_le hz]
      exact fun y hy => hd y (hx.trans hy.1)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mpr hi
  rw [← hf, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set hint (ae_of_all _ fun y =>
    mul_nonneg (exp_pos _).le (le_max_right _ _)) hsub.eventuallyLE)
  refine setIntegral_mono_on (hi.const_mul _) (hint.mono_set hsub) measurableSet_Ioc ?_
  intro y hy
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_sub hy.2 le_rfl) (neg_nonpos.mpr hw.le)))
      (le_max_right _ _))

private lemma weighted_growth {q : Polynomial ℝ} {x z β : ℝ} (hz : x ≤ z)
    (hp : ∀ y ≥ x, 0 < q.eval y)
    (hlog : ∀ y ≥ x, q.derivative.eval y / q.eval y ≤ β - w) :
    q.eval z * exp (-β*z + w*(z-x)) ≤ q.eval x * exp (-β*x) := by
  let g := fun y => -β*y + w*(y-x)
  have h : AntitoneOn (fun y => q.eval y * exp (g y)) (Set.Ici x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun y => (q.derivative.eval y - (β-w) * q.eval y) * exp (g y))
      (convex_Ici _) (by unfold g; fun_prop) ?_ ?_
    · intro y _
      have hg : HasDerivAt g (-β + w) y := by
        convert! ((hasDerivAt_id' y).const_mul (-β)).add
          (((hasDerivAt_id' y).sub_const x).const_mul w) using 1
        ring
      apply HasDerivAt.hasDerivWithinAt
      convert! (q.hasDerivAt y).mul hg.exp using 1
      ring
    · intro y hy
      have hy' : x ≤ y := interior_subset hy
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((div_le_iff₀ (hp y hy')).mp (hlog y hy'))) (exp_pos _).le
  simpa [g] using h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz

/-- At a point z beyond the largest root, control the exponentially
weighted determinant by its positive variation starting at that root. -/
theorem variation_bound (hn : 1 ≤ n) (hnm : n ≤ m) (B : Matrix (Fin m) (Fin n) ℝ)
    {s β w z : ℝ} (hs : 0 < s) (hw : 0 < w) (_hβ : 0 < β)
    (hE : √m + √n + s ≤ NLAlib.singularValues B 0)
    (hz : (NLAlib.singularValues B 0)^2 < z)
    (hlog : ∀ y : ℝ, (√m + √n + s)^2 ≤ y →
      (evolve m (X^n)).derivative.eval y / (evolve m (X^n)).eval y ≤ β - w) :
    let x := (√m + √n + s)^2
    (Bᵀ * B).charpoly.eval z * exp (-β*z) ≤
      (evolve m (X^n)).eval x * exp (-β*x) * variation B x w := by
  intro x
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let q := evolve m (X^n)
  let P := (Bᵀ * B).charpoly
  let f := fun y => P.eval y / q.eval y
  have hx : x ≤ (NLAlib.singularValues B 0)^2 := pow_le_pow_left₀ (by positivity) hE 2
  have hxz := hx.trans hz.le
  have hp : ∀ y ≥ x, 0 < q.eval y := fun y hy =>
    (evolve_X_pow_bounds hn hnm le_rfl
      ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hs.le) 2).trans hy)).1
  have hroot : f ((NLAlib.singularValues B 0)^2) = 0 := by
    unfold f P
    rw [gram_root, zero_div]
  have hd : ∀ y ≥ x, DifferentiableAt ℝ f y := fun y hy =>
    ((P.hasDerivAt y).div (q.hasDerivAt y) (hp y hy).ne').differentiableAt
  have hv := variation_from_zero hw hx hz.le hroot hd (uniform_slope hn hnm B hs)
    (variation_integrable hn hnm B hs hw)
  have hv₀ : 0 ≤ variation B x w :=
    integral_nonneg fun _ => mul_nonneg (exp_pos _).le (le_max_right _ _)
  calc
    _ = q.eval z * exp (-β*z + w*(z-x)) * (exp (-w*(z-x)) * f z) := by
      rw [← mul_assoc, mul_assoc (q.eval z), ← exp_add,
        show -β*z + w*(z-x) + -w*(z-x) = -β*z by ring]
      unfold f P
      have hq := hp z hxz
      field_simp
    _ ≤ q.eval z * exp (-β*z + w*(z-x)) * variation B x w :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg (hp z hxz).le (exp_pos _).le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (weighted_growth hxz hp hlog) hv₀

end Variation

section ExpectedVariation

open MeasureTheory ProbabilityTheory Set Finset
open scoped Matrix

private lemma weight_integral (x : ℝ) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun y => Real.exp (-w * (y - x))) (Ici x) ∧
    (∫ y in Ici x, Real.exp (-w * (y - x))) = 1 / w := by
  simp_rw [mul_sub, Real.exp_sub]
  constructor
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hw) x).div_const _
  · rw [integral_Ici_eq_integral_Ioi, integral_div,
      integral_exp_mul_Ioi (neg_neg_of_pos hw) x]
    field_simp

variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s w : ℝ} {E : Set Ω}

private lemma positive_part_bound {f : Ω → ℝ} {M : ℝ} (hf : MemLp f 2 μ)
    (hM : 0 ≤ M) (hsecond : (∫ ω, f ω ^ 2 ∂μ) ≤ M ^ 2) :
    (∫ ω in E, max (f ω) 0 ∂μ) ≤ √(μ.real E) * M := by
  have hcs := SingularValueBounds.integral_mul_sq_le (memLp_const (1 : ℝ)) (hf.pos_part.restrict E)
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] at hcs
  have hs : (∫ ω in E, max (f ω) 0 ^ 2 ∂μ) ≤ M ^ 2 := by
    refine (setIntegral_le_integral hf.pos_part.integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _)).trans (le_trans ?_ hsecond)
    refine integral_mono hf.pos_part.integrable_sq hf.integrable_sq fun ω => ?_
    rw [sq_le_sq, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have h := Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left hs measureReal_nonneg))
  rwa [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq hM] at h

/-- For a centred random variable, combine Cauchy–Schwarz on E and its
complement. The two integrals have opposite signs, so the squared integral
on E gains a factor of the probability of its complement. -/
private lemma centred_positive_part_bound {f : Ω → ℝ} {M : ℝ} (hf : MemLp f 2 μ)
    (hM : 0 ≤ M) (hsecond : (∫ ω, f ω ^ 2 ∂μ) ≤ M ^ 2)
    (hmean : (∫ ω, f ω ∂μ) = 0) (hE : NullMeasurableSet E μ) (hp : 5/9 ≤ μ.real E) :
    (∫ ω in E, max (f ω) 0 ∂μ) ≤ √(μ.real E) * (5/6 * M) := by
  have hi := hf.integrable (by norm_num)
  have cs (S : Set Ω) :
      (∫ ω in S, f ω ∂μ) ^ 2 ≤ μ.real S * (∫ ω in S, f ω ^ 2 ∂μ) := by
    simpa only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] using
      SingularValueBounds.integral_mul_sq_le (memLp_const (1 : ℝ)) (hf.restrict S)
  have hcompl : (∫ ω in Eᶜ, f ω ∂μ) = -(∫ ω in E, f ω ∂μ) := by
    linarith only [integral_add_compl₀ hE hi, hmean]
  have hcov : (∫ ω in E, f ω ∂μ) ^ 2 ≤
      μ.real E * μ.real Eᶜ * (∫ ω, f ω ^ 2 ∂μ) := by
    have hc := cs Eᶜ
    rw [hcompl, neg_sq] at hc
    have h₁ := mul_le_mul_of_nonneg_left hc (measureReal_nonneg (μ := μ) (s := E))
    have h₂ := mul_le_mul_of_nonneg_left (cs E) (measureReal_nonneg (μ := μ) (s := Eᶜ))
    rw [← integral_add_compl₀ hE hf.integrable_sq, probReal_compl_eq_one_sub₀ hE]
    rw [probReal_compl_eq_one_sub₀ hE] at h₁ h₂
    linarith only [h₁, h₂]
  have hs : (∫ ω in E, f ω ∂μ) ≤ √(μ.real E) * (2/3 * M) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (hcov.trans (mul_le_mul_of_nonneg_left hsecond (by positivity))).trans ?_
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg, probReal_compl_eq_one_sub₀ hE]
    linarith only [mul_le_mul_of_nonneg_right hp
      (show 0 ≤ μ.real E * M ^ 2 by positivity)]
  have ha := positive_part_bound (E := E) hf.norm hM
    (by simpa only [Real.norm_eq_abs, sq_abs] using hsecond)
  simp only [max_eq_left (norm_nonneg _)] at ha
  have hsum : 2 * (∫ ω in E, max (f ω) 0 ∂μ) =
      (∫ ω in E, ‖f ω‖ ∂μ) + ∫ ω in E, f ω ∂μ := by
    rw [← integral_const_mul, ← integral_add hi.norm.integrableOn hi.integrableOn]
    apply integral_congr_ae
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    rcases le_total (f ω) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  linarith only [ha, hs, hsum]

private lemma slope_aemeasurable (hn : 1 ≤ n) (hnm : n ≤ m)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hs : 0 < s) (E : Set Ω) :
    AEMeasurable (Function.uncurry (detSlope A))
      ((volume.restrict (Ici ((√m + √n + s)^2))).prod (μ.restrict E)) := by
  let x := (√m + √n + s)^2
  let ν := volume.restrict (Ici x)
  let S := (univ : Finset (Fin m)).powerset.filter (fun D => D.card ≤ n)
  have hsum : AEMeasurable (fun p : ℝ × Ω =>
      ∑ D ∈ S, coeffSlope m n D.card p.1 * centred (normalVolume A) D p.2)
      (ν.prod (μ.restrict E)) := by
    refine Finset.aemeasurable_fun_sum _ fun D hD => ?_
    have hc : Measurable (coeffSlope m n D.card) := by
      unfold coeffSlope
      exact measurable_const.mul (measurable_deriv _)
    have hd := centred_memLp (normalVolume_memLp hsg) (mem_filter.mp hD).2
    exact (hc.comp measurable_fst).aemeasurable.mul (hd.restrict E).aemeasurable.comp_snd
  have hy : ∀ᵐ p : ℝ × Ω ∂ν.prod (μ.restrict E), x ≤ p.1 := by
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ici.preimage measurable_fst)).mpr
      ((ae_restrict_mem measurableSet_Ici).mono fun _ h => ae_of_all _ fun _ => h)
  exact hsum.congr (hy.mono fun p hp => (detSlope_expansion hn hnm hs hp p.2).symm)

/-- Fubini applied to the exponentially weighted positive derivative.
The bound on its second moment is uniform above the edge. -/
private theorem expected_variation_of_integral (hn : 1 ≤ n) (hnm : n ≤ m)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hs : 0 < s) (hw : 0 < w) (E : Set Ω)
    {H : ℝ} (hslope : ∀ y ≥ (√m + √n + s)^2, (∫ ω in E, max (detSlope A y ω) 0 ∂μ) ≤ H) :
    let x := (√m + √n + s)^2
    IntegrableOn (fun ω => variation (A ω) x w) E μ ∧
    (∫ ω in E, variation (A ω) x w ∂μ) ≤ H / w := by
  intro x
  let ν := volume.restrict (Ici x)
  let g (y : ℝ) := Real.exp (-w * (y - x))
  let f (y : ℝ) (ω : Ω) := g y * max (detSlope A y ω) 0
  have hf : AEStronglyMeasurable (Function.uncurry f) (ν.prod (μ.restrict E)) := by
    have hg : Measurable g := by unfold g; fun_prop
    exact ((hg.comp measurable_fst).aemeasurable.mul
      ((slope_aemeasurable hn hnm hsg hs E).max aemeasurable_const)).aestronglyMeasurable
  have hpos (y : ℝ) (ω : Ω) : 0 ≤ f y ω :=
    mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  have hy : ∀ᵐ y ∂ν, x ≤ y := ae_restrict_mem measurableSet_Ici
  have hbound : ∀ᵐ y ∂ν, (∫ ω in E, f y ω ∂μ) ≤ g y * H := by
    filter_upwards [hy] with y hy'
    unfold f
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hslope y hy') (Real.exp_pos _).le
  have hg : Integrable g ν := (weight_integral x hw).1
  have hint : Integrable (Function.uncurry f) (ν.prod (μ.restrict E)) := by
    refine (integrable_prod_iff hf).mpr ⟨?_, ?_⟩
    · exact hy.mono fun y hy' => (((detSlope_memLp hn hnm hsg hs hy').pos_part.restrict E).integrable
        (by norm_num)).const_mul (g y)
    · refine (hg.mul_const H).mono' hf.norm.integral_prod_right' ?_
      filter_upwards [hbound] with y h
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simpa only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hpos _ _)] using h
  refine ⟨hint.integral_prod_right, ?_⟩
  change (∫ ω in E, ∫ y, f y ω ∂ν ∂μ) ≤ _
  rw [← integral_integral_swap hint]
  refine (integral_mono_ae hint.integral_prod_left (hg.mul_const _) hbound).trans_eq ?_
  rw [integral_mul_const, show (∫ y, g y ∂ν) = 1 / w from (weight_integral x hw).2]
  ring

theorem expected_variation_of_second (hn : 1 ≤ n) (hnm : n ≤ m)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hs : 0 < s) (hw : 0 < w) (E : Set Ω)
    {M : ℝ} (hM : 0 ≤ M)
    (hsecond : ∀ y ≥ (√m + √n + s)^2, (∫ ω, detSlope A y ω ^ 2 ∂μ) ≤ M ^ 2) :
    let x := (√m + √n + s)^2
    IntegrableOn (fun ω => variation (A ω) x w) E μ ∧
    (∫ ω in E, variation (A ω) x w ∂μ) ≤ √(μ.real E) * M / w :=
  expected_variation_of_integral hn hnm hsg hs hw E fun y hy =>
    positive_part_bound (detSlope_memLp hn hnm hsg hs hy) hM (hsecond y hy)

theorem expected_variation (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hs : 0 < s) (hw : 0 < w) (E : Set Ω) :
    let x := (√m + √n + s)^2
    let r := edgeRatio m n s
    let D := √m * √n * (1/r - r)
    IntegrableOn (fun ω => variation (A ω) x w) E μ ∧
    (∫ ω in E, variation (A ω) x w ∂μ) ≤ √(μ.real E) * (4*r / (w*D*(1-r^2)^2)) := by
  intro x r D
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  have hm := hn.trans hnm
  have hD : 0 < D := by
    unfold D
    exact mul_pos (by positivity) (sub_pos.mpr ((lt_div_iff₀ hr).mpr (by nlinarith)))
  have hM : 0 ≤ 4*r / (D * (1-r^2)^2) := by positivity
  obtain ⟨hint, h⟩ := expected_variation_of_second hn hnm hsg hs hw E hM
    (fun _ hy => (detSlope_second hn hnm hi hiso hsg hs hy).1)
  exact ⟨hint, h.trans_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)⟩

/-- The two improvements apply together when the displacement
is at most one, the edge ratio is at least a third and E violates the target. -/
theorem expected_variation_sharp (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hs : 0 < s) (hw : 0 < w) (hs' : s ≤ 1) (hr₀ : 1/3 ≤ edgeRatio m n s)
    (hE : NullMeasurableSet E μ) (hp : Real.exp (-(s^2)/2) < μ.real E) :
    let x := (√m + √n + s)^2
    let r := edgeRatio m n s
    let D := √m * √n * (1/r - r)
    IntegrableOn (fun ω => variation (A ω) x w) E μ ∧
    (∫ ω in E, variation (A ω) x w ∂μ) ≤
      √(μ.real E) * (4*(5/6)*(4/5)*r / (w*D*(1-r^2)^2)) := by
  intro x r D
  have hprob : 5/9 ≤ μ.real E := by
    refine le_trans ?_ hp.le
    rw [neg_div, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
    have h := Real.exp_le_exp.mpr (pow_le_one₀ hs.le hs' (n := 2))
    linarith only [h, Real.exp_one_lt_d9]
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  have hm := hn.trans hnm
  have hD : 0 < D := by
    unfold D
    exact mul_pos (by positivity) (sub_pos.mpr ((lt_div_iff₀ hr).mpr (by nlinarith)))
  have hM : 0 ≤ 4*(4/5)*r / (D * (1-r^2)^2) := by positivity
  obtain ⟨hint, h⟩ := expected_variation_of_integral hn hnm hsg hs hw E
    (fun _ hy => centred_positive_part_bound (detSlope_memLp hn hnm hsg hs hy) hM
      ((detSlope_second hn hnm hi hiso hsg hs hy).2 hr₀)
      (detSlope_mean hn hnm hi hiso hsg hs hy) hE hprob)
  exact ⟨hint, h.trans_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)⟩

end ExpectedVariation

end SubGaussian.UpperTails
