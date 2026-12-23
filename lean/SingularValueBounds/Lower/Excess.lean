import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Two estimates of the excess using one compressed spectrum -/

namespace SingularValueBounds.KL
open Finset

variable {ι : Type*} [Fintype ι]

/-- The shift identity is required only below the first compressed pole.
The estimate above that pole follows directly from the numerator. -/
theorem compression_excess {β Z : ι → ℝ} {U E ξ ρ : ℝ}
    (hβ : ∀ i, 0 ≤ β i) (hz : ∀ i, 0 ≤ Z i) (hρ : 0 ≤ ρ) (htop : ∀ i, β i ≤ ρ)
    (hu : 0 ≤ U) (he : 0 ≤ E) (hx : 0 ≤ ξ) (hc : ξ * E ≤ U)
    (hid : ξ * ρ < 1 → E ≤ ∑ i, β i / (1 - ξ * β i) * Z i) :
    let V := ∑ i, β i * Z i
    let S := ∑ i, β i ^ 2 * Z i
    E ≤ V + ρ * U ∧
      ∀ H : ℝ, let f := max 0 (E - max V H)
               f ≤ ρ * U ∧ f * (f + H - ρ * U) ≤ U * S := by
  intro V S
  have hv : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (hβ i) (hz i)
  have hs : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hz i)
  have he' : E ≤ V + ρ * U ∧ (ρ*U < E → (E - V) * (E - ρ * U) ≤ U * S) := by
    by_cases h : E ≤ ρ * U
    · exact ⟨h.trans (le_add_of_nonneg_left hv), fun h' => (h'.not_ge h).elim⟩
    have hlt := lt_of_not_ge h
    have hgap : ξ * ρ < 1 := by
      by_contra! hge
      nlinarith only [hlt, mul_le_mul_of_nonneg_left hc hρ, mul_le_mul_of_nonneg_right hge he]
    have hd (i) : 0 < 1 - ξ * β i :=
      sub_pos.mpr ((mul_le_mul_of_nonneg_left (htop i) hx).trans_lt hgap)
    have hp := sub_pos.mpr hgap
    have h₁ : (1 - ξ * ρ) * E ≤ V := by
      apply (mul_le_mul_of_nonneg_left (hid hgap) hp.le).trans
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hz i)
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (hd i)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (htop i) hx) (hβ i)]
    refine ⟨by nlinarith only [h₁, mul_le_mul_of_nonneg_left hc hρ], fun _ => ?_⟩
    by_cases hv' : E ≤ V
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv') (sub_nonneg.mpr hlt.le)).trans
        (mul_nonneg hu hs)
    have h₂ : (1 - ξ * ρ) * (E - V) ≤ ξ * S := by
      apply (mul_le_mul_of_nonneg_left (sub_le_sub_right (hid hgap) V) hp.le).trans
      dsimp only [V, S]
      rw [← sum_sub_distrib, mul_sum, mul_sum]
      apply sum_le_sum
      intro i _
      have hi : β i / (1 - ξ * β i) * Z i - β i * Z i =
          ξ * (β i ^ 2 * Z i) / (1 - ξ * β i) := by
        rw [div_mul_eq_mul_div, div_sub' (hd i).ne']
        congr 1
        ring
      rw [hi, ← mul_div_assoc]
      apply (div_le_iff₀ (hd i)).mpr
      have hnon := mul_nonneg hx (mul_nonneg (sq_nonneg (β i)) (hz i))
      exact (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (mul_le_mul_of_nonneg_left (htop i) hx) 1) hnon).trans_eq (mul_comm _ _)
    calc
      _ ≤ (1 - ξ * ρ) * (E - V) * E := by
        nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hρ)
          (sub_nonneg.mpr (le_of_not_ge hv'))]
      _ ≤ ξ * S * E := mul_le_mul_of_nonneg_right h₂ he
      _ ≤ U * S := by nlinarith only [mul_le_mul_of_nonneg_right hc hs]
  refine ⟨he'.1, ?_⟩
  intro H f
  have hf : f ≤ ρ * U :=
    max_le (mul_nonneg hρ hu) (by linarith only [he'.1, le_max_left V H])
  refine ⟨hf, ?_⟩
  have hf0 : 0 ≤ f := le_max_left _ _
  rcases hf0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact mul_nonneg hu hs
  have hfe : f = E - max V H := max_eq_right (le_of_lt (lt_of_not_ge fun h =>
    h0.not_ge (max_le le_rfl h)))
  have hfv : f ≤ E - V := by rw [hfe]; exact sub_le_sub_left (le_max_left _ _) _
  have hfh : f + H ≤ E := by linarith only [hfe, le_max_right V H]
  rcases le_or_gt E (ρ * U) with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hf0 (by linarith)).trans (mul_nonneg hu hs)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hfh _) hf0).trans
    ((mul_le_mul_of_nonneg_right hfv (sub_nonneg.mpr h.le)).trans (he'.2 h))

end SingularValueBounds.KL
