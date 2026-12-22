import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The trace-preserving shift in a diagonal basis

The entries of the unperturbed resolvent are `r i`. After shifting by
`δ` and adding a row `b`, the updated resolvent is `A` and `c = A b`.
The inverse `Q` on the orthogonal complement of `r` is extended by zero
along `r`. The proof uses no division by `1 - δ * r i`, so it also applies
when the shift reaches an eigenvalue of the unperturbed matrix.
-/

namespace SingularValueBounds.KL
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two off-diagonal terms cancel without inverting the diagonal factor. -/
private theorem compression_cross {y r bi bj cj zij zi zj q a : ℝ}
    (hdiag : y * q = 1 - r * zi) (hentry : y * zij = -(r * zj))
    (ha : y * a = -(r * bi * cj)) :
    r * bi * (zj * q - zi * zij) * (bj * cj) = -(a * bj * zj) := by
  linear_combination -a * bj * zj * hdiag + a * bj * zi * hentry +
    (zj * q - zi * zij) * bj * ha

set_option maxHeartbeats 800000 in
/-- The shift equals the quadratic form with diagonal coefficients
`1 - Q i i`. The hypotheses express the inverse equations and equality
of traces in the eigenbasis of the original resolvent. -/
theorem compressed_shift_identity (r b c z : ι → ℝ) (A Q : ι → ι → ℝ)
    (δ κ : ℝ) (hr : ∀ i, r i ≠ 0)
    (hc : ∀ i, c i = ∑ j, A j i * b j)
    (hA : ∀ i j, (1 - δ * r i) * A i j =
      (if i = j then r i else 0) - r i * b i * c j)
    (htr : ∑ i, A i i = ∑ i, r i)
    (hQ : ∀ i j, (1 - δ * r i) * Q i j =
      (if i = j then 1 else 0) - r i * z j)
    (hsym : ∀ i j, Q i j = Q j i)
    (hQr : ∀ i, ∑ j, Q i j * r j = 0)
    (hz : ∀ i, (1 - δ * r i) * z i = κ * r i)
    (hzr : ∑ i, z i * r i = 1) :
    δ = ∑ i, (1 - Q i i) * b i ^ 2 := by
  let d := fun i => (A i i - r i) / r i
  have hd (i) : r i * d i = A i i - r i := by
    dsimp [d]
    field_simp [hr i]
  have hzero : ∑ i, r i * d i = 0 := by
    simp_rw [hd, sum_sub_distrib, htr, sub_self]
  have he (i) : b i * c i = δ * r i - (1 - δ * r i) * d i := by
    apply mul_left_cancel₀ (hr i)
    have ha := hA i i
    rw [if_pos rfl] at ha
    linear_combination ha + (1 - δ * r i) * hd i
  have hδ : ∑ i, z i * (b i * c i) = δ := by
    calc
      _ = ∑ i, (δ * (z i * r i) - κ * (r i * d i)) := by
        apply sum_congr rfl
        intro i _
        rw [he]
        linear_combination -d i * hz i
      _ = δ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hzr, hzero]; ring
  have hqd (i) : ∑ j, Q i j * (b j * c j) = -d i := by
    calc
      _ = ∑ j, (δ * (Q i j * r j) + z i * (r j * d j) -
          (if i = j then d j else 0)) := by
        apply sum_congr rfl
        intro j _
        have h := hQ j i
        rw [← hsym i j] at h
        rw [he]
        by_cases hij : i = j
        · rw [if_pos hij.symm] at h
          rw [if_pos hij]
          linear_combination -d j * h
        · rw [if_neg (Ne.symm hij)] at h
          rw [if_neg hij]
          linear_combination -d j * h
      _ = -d i := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hQr, hzero]
        simp
  have hrow (i) : ∑ j, A i j * b j * z j = (1 - Q i i) * b i := by
    have hdiag := hQ i i
    rw [if_pos rfl] at hdiag
    have hsum : ∑ j, (if i = j then A i i * b i * z i else 0) - ∑ j, A i j * b j * z j =
        r i * b i * (Q i i * δ - z i * (-d i)) := by
      rw [← sum_sub_distrib, ← hδ, ← hqd i, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl]
        ring
      · rw [if_neg hij, zero_sub]
        have h1 := hQ i j
        have h2 := hA i j
        rw [if_neg hij, zero_sub] at h1 h2
        linear_combination -(compression_cross (bj := b j) hdiag h1 h2)
    simp only [sum_ite_eq, mem_univ, if_true] at hsum
    linear_combination -hsum + b i * hdiag - b i * z i * hd i
  calc
    δ = ∑ i, z i * (b i * c i) := hδ.symm
    _ = ∑ i, ∑ j, A j i * b i * z i * b j := by
      apply sum_congr rfl
      intro i _
      rw [hc, mul_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_mul, hrow]
      ring

end SingularValueBounds.KL
