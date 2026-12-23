import SingularValueBounds.QuadraticForms.ScalarMoments

/-!
# Averaging directional moments over signs

The second and fourth moments of a signed sum retain information on
how dispersed the coefficients are. A power tangent transports this
gain to the higher moments.
-/
namespace SingularValueBounds.KL.GeneralUpper
open Finset
noncomputable section

def sign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma sign_not (b : Bool) : sign (!b) = - sign b := by
  cases b <;> norm_num [sign]

@[simp] lemma sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

variable {ι : Type*} [Fintype ι]

private lemma average_insert [DecidableEq ι] (a : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∉ s)
    (F : ℝ → ℝ) :
    2 * (∑ e : ι → Bool, F (∑ k ∈ insert i s, sign (e k) * a k)) =
      ∑ e : ι → Bool, (F ((∑ k ∈ s, sign (e k) * a k) + a i) +
        F ((∑ k ∈ s, sign (e k) * a k) - a i)) := by
  classical
  let f (e : ι → Bool) := F (∑ k ∈ insert i s, sign (e k) * a k)
  let flip (e : ι → Bool) (k : ι) := if k=i then !(e k) else e k
  have hflip : Function.Involutive flip := by
    intro e
    ext k
    by_cases h : k=i <;> simp [flip,h]
  have h := Equiv.sum_comp hflip.toPerm f
  change (∑ e, f (flip e)) = ∑ e, f e at h
  change 2 * (∑ e, f e) = _
  rw [two_mul, ← sum_add_distrib]
  have heq : ∑ e, (f e + f e) = ∑ e, (f e + f (flip e)) := by
    rw [sum_add_distrib, sum_add_distrib, h]
  rw [heq]
  apply sum_congr rfl
  intro e _
  have hs : (∑ k ∈ s, sign (flip e k) * a k) = ∑ k ∈ s, sign (e k) * a k := by
    apply sum_congr rfl
    intro k hk
    simp [flip, show k ≠ i by rintro rfl; exact hi hk]
  unfold f
  rw [sum_insert hi, sum_insert hi, hs]
  have hfi : flip e i = !(e i) := by simp [flip]
  rw [hfi, sign_not]
  cases he : e i <;> simp [sign, sub_eq_add_neg, add_comm]

variable [DecidableEq ι]

theorem sign_moments (a : ι → ℝ) (s : Finset ι) :
    let N := (Fintype.card (ι → Bool) : ℝ)
    (∑ e : ι → Bool, (∑ k ∈ s, sign (e k) * a k)^2) = N * (∑ k ∈ s, (a k)^2) ∧
    (∑ e : ι → Bool, (∑ k ∈ s, sign (e k) * a k)^4) =
      N * (3*(∑ k ∈ s, (a k)^2)^2 - 2*(∑ k ∈ s, (a k)^4)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨h₂,h₄⟩ := ih
    constructor
    · have h := average_insert a hi (fun t => t^2)
      have hid (x y : ℝ) : (x+y)^2 + (x-y)^2 = 2*x^2 + 2*y^2 := by ring
      simp only [hid, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, h₂] at h
      rw [sum_insert hi]
      linarith only [h]
    · have h := average_insert a hi (fun t => t^4)
      have hid (x y : ℝ) : (x+y)^4 + (x-y)^4 = 2*x^4 + (12*y^2)*x^2 + 2*y^4 := by ring
      simp only [hid, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, h₂, h₄] at h
      rw [sum_insert hi, sum_insert hi]
      linarith only [h]

private lemma power_lower (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((k:ℝ)+1)*x^2*y^k - k*x*y^(k+1) ≤ x^(k+2) := by
  rcases hy.eq_or_lt with h|h
  · subst y
    cases k <;> simp [pow_nonneg hx]
  have h₁ := one_add_mul_le_pow
    (show -2 ≤ x/y-1 by linarith [div_nonneg hx h.le]) (k+1)
  rw [show 1+(x/y-1)=x/y by ring, div_pow] at h₁
  push_cast at h₁
  have h₂ := (le_div_iff₀ (by positivity)).mp h₁
  have h₃ := mul_le_mul_of_nonneg_left h₂ hx
  simp only [pow_succ] at h₃ ⊢
  field_simp at h₃
  linarith only [h₃]

theorem sign_lower (a : ι → ℝ) (k : ℕ) :
    let N := (Fintype.card (ι → Bool) : ℝ)
    let U := ∑ i, (a i)^2
    N * ((2*(k:ℝ)+3)*U^(k+2) - (2*k+2)*(∑ i, (a i)^4)*U^k) ≤
      ∑ e : ι → Bool, (∑ i, sign (e i) * a i)^(2*(k+2)) := by
  intro N U
  have hu : 0 ≤ U := sum_nonneg (fun i _ => sq_nonneg _)
  have h := sum_le_sum (s := univ) (fun (e : ι → Bool) _ =>
    power_lower k (sq_nonneg (∑ i, sign (e i) * a i)) hu)
  simp only [← pow_mul, show 2*2 = 4 by decide, sum_sub_distrib,
    ← sum_mul, ← mul_sum, (sign_moments a univ).1, (sign_moments a univ).2] at h
  refine le_trans (le_of_eq ?_) h
  unfold N U
  ring

lemma coordinate_power (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((k:ℝ)+2)*x^2*y^k ≤ 2*x^(k+2) + k*y^(k+2) := by
  have h := power_lower k hx hy
  have hs := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (pow_nonneg hy k))
    (sq_nonneg (x-y))
  simp only [pow_succ] at h ⊢
  linarith only [h, hs]

end
end SingularValueBounds.KL.GeneralUpper
