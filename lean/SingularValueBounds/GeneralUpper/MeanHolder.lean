import SingularValueBounds.GeneralUpper.MeanPrior
import SingularValueBounds.GeneralUpper.MeanTangent

/-!
# Exponential moment weighted by the shift

Apply Young's inequality with the two inputs normalized so each
term on the right has expectation at most its coefficient.
-/
open MeasureTheory Real
namespace SingularValueBounds.KL.GeneralUpper

private lemma young_nat {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (u : ℕ) :
    u*x ≤ (x/y)^u * y + (u-1)*y := by
  have h := one_add_mul_le_pow (show -2 ≤ x/y-1 by linarith [div_nonneg hx hy.le]) u
  rw [show 1+(x/y-1)=x/y by ring] at h
  have h₁ := mul_le_mul_of_nonneg_right h hy.le
  rw [add_mul,mul_assoc,sub_mul,div_mul_cancel₀ _ hy.ne'] at h₁
  linarith

noncomputable def nextRate (s : ℝ) (u : ℕ) := s*u/((u:ℝ)-1)

private lemma exponential_young {u : ℕ} (hu : 2 ≤ u) {x c : ℝ} (hx : 0 ≤ x)
    (hc : 0 < c) (s z H B : ℝ) :
    ((u:ℝ)*c*exp (-H)) * (x*exp (s*z)) ≤
      (c^u*exp (((u:ℝ)-1)*B-u*H))*x^u +
        (((u:ℝ)-1)*exp (-B))*exp (nextRate s u*z) := by
  let v := nextRate s u
  have hu' : (1:ℝ) < u := by exact_mod_cast hu
  have hh : (u:ℝ)*(s*z-H-(v*z-B))+(v*z-B) = ((u:ℝ)-1)*B-u*H := by
    unfold v nextRate
    field_simp [(sub_pos.mpr hu').ne']
    ring
  have h := young_nat (x:=c*x*exp (s*z-H)) (by positivity) (exp_pos (v*z-B)) u
  rw [mul_div_assoc, ← exp_sub, mul_pow, ← exp_nat_mul, mul_assoc _ (exp _),
    ← exp_add, hh, exp_sub (s*z), exp_sub (v*z), mul_pow] at h
  simp only [exp_neg, div_eq_mul_inv, v] at h ⊢
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Q : Ω → ℝ} {c s H B t F : ℝ} {u : ℕ}

set_option maxHeartbeats 900000 in
lemma holder_from_tail (hu : 2 ≤ u) (hx : Measurable X) (hq : Measurable Q)
    (h0 : ∀ ω, 0 ≤ X ω) (hc : 0 < c) (ht : 0 < t)
    (hTail : ∀ y : ℝ, 0 ≤ y → μ.real {ω | y < X ω} ≤ exp F * exp (-(t*c*y)))
    (hi : Integrable (fun ω => exp (nextRate s u * Q ω)) μ)
    (hb : (∫ ω, exp (nextRate s u * Q ω) ∂μ) ≤ exp B)
    (hH : ((u:ℝ)-1)*B + F + log (u.factorial:ℝ) - u*log t ≤ u*H) :
    Integrable (fun ω => X ω*exp (s*Q ω)) μ ∧
      (∫ ω, X ω*exp (s*Q ω) ∂μ) ≤ exp H/c := by
  have hu' : (1:ℝ) < u := by exact_mod_cast hu
  have hm : Integrable (fun ω => X ω^u) μ ∧
      (∫ ω, X ω^u ∂μ) ≤ exp F*(u.factorial:ℝ)/(t*c)^u := by
    have h := exponential_tail_moment hx.aemeasurable h0 (exp_nonneg F) (mul_pos ht hc) hTail (u-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ u)] at h
  let k := (u:ℝ)*c*exp (-H)
  let a := c^u*exp (((u:ℝ)-1)*B-u*H)
  let b := ((u:ℝ)-1)*exp (-B)
  let V := fun ω => X ω*exp (s*Q ω)
  have hk : 0 < k := by unfold k; positivity
  have ha : 0 < a := by unfold a; positivity
  have h1 := sub_pos.mpr hu'
  have h2 : 0 < b := by unfold b; positivity
  have hpt := fun ω => exponential_young hu (h0 ω) hc s (Q ω) H B
  have hki : Integrable (fun ω => k*V ω) μ := by
    apply ((hm.1.const_mul a).add (hi.const_mul b)).mono' (by unfold V; fun_prop)
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hk.le (mul_nonneg (h0 ω) (exp_nonneg _)))]
    exact hpt ω
  have h := integral_mono hki ((hm.1.const_mul a).add (hi.const_mul b)) (fun ω => hpt ω)
  rw [integral_const_mul, integral_add' (hm.1.const_mul a) (hi.const_mul b),
    integral_const_mul, integral_const_mul] at h
  have he : a * (exp F*(u.factorial:ℝ)/(t*c)^u) ≤ 1 := by
    have hf : (0:ℝ) < u.factorial := by positivity
    have hh := Real.exp_le_exp.mpr hH
    rw [exp_sub,exp_add,exp_log hf,exp_add,exp_nat_mul,Real.exp_log ht] at hh
    unfold a
    rw [exp_sub,mul_pow]
    field_simp at hh ⊢
    linarith only [hh]
  have he' : b*exp B = (u:ℝ)-1 := by
    unfold b
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  constructor
  · simpa only [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul] using hki.const_mul k⁻¹
  apply (mul_le_mul_iff_right₀ hk).mp
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hm.2 ha.le)
    (mul_le_mul_of_nonneg_left hb h2.le)).trans ?_)
  rw [he',show k*(exp H/c) = (u:ℝ) by unfold k; rw [exp_neg]; field_simp]
  linarith only [he]

end SingularValueBounds.KL.GeneralUpper
