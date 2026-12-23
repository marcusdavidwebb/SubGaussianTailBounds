import SingularValueBounds.UnitLower.Envelope
import SingularValueBounds.UnitLower.Laplace

/-! # From mixed costs to deterministic one-row denominators -/

namespace SubGaussian.UnitLower

noncomputable section

variable {s θ K m x v l r : ℝ} {j : ℕ}

theorem scaled_cost {F ε k : ℝ} (hF : 0 < F) (hε : 0 < ε)
    (hs : 0 < s) (hK : 0 ≤ K) (hk : -s ≤ k) (hcap : F*(s+K) ≤ ε) :
    F/(1+ε)*(F⁻¹+s+k) ≤ 1-ε/(1+ε)*((K-k)/(s+K)) := by
  have h := mul_le_mul_of_nonneg_right hcap (by linarith : 0 ≤ s+k)
  field_simp
  linarith only [h]

private theorem denominator_base (hm : 0 ≤ m) (hl : 0 < l) :
    (1/2+2*x^2)*l+m/(1+l*m/2) ≤ 1+2*x^2*l+l^2/4-(1-m)/(1+l/2)^2 := by
  have h : m/(1+l*m/2)+(1-m)/(1+l/2)^2 ≤ 1/(1+l/2) := by
    field_simp
    linarith only [mul_nonneg hl.le (sq_nonneg (1-m))]
  have h' : 1/(1+l/2) ≤ 1-l/2+l^2/4 := by
    rw [div_le_iff₀ (by positivity : 0 < 1+l/2)]
    linarith only [pow_nonneg hl.le 3]
  linarith only [h,h']

/-- Either use the mixed-moment slack or use the stronger variance and
mean bounds on the first rows. -/
theorem denominator_le (hl : 0 < l) (hm : 0 ≤ m) (hs : 0 < s)
    (hK : 0 ≤ K) (hv : 1 ≤ v) (hv' : v ≤ 2) (hj : 1 ≤ j)
    (hx : x^2 ≤ 1/j) (hr : 0 ≤ r) (hr' : 0 < r → 2 ≤ j)
    (hgain : m ≤ 1-θ*r)
    (hcost : m ≤ 1-θ*((K-mixedEnvelope θ s (imbalance x))/(s+K)))
    (hslack : (imbalance x+1-v)*l*(1+l/2)^2*(s+K) ≤
      θ*(K-mixedEnvelope θ s (imbalance x))) :
    (1/2+2*x^2)*l + m/(1+l*m/2) ≤
      1+v*l+l^2/4-l*max 0 (v-2/j)-θ*r/(1+l/2)^2 := by
  have hbase := denominator_base (x := x) hm hl
  refine hbase.trans ?_
  by_cases h : 2 ≤ j
  · have hj' : 2 ≤ (j : ℝ) := by exact_mod_cast h
    have h₁ : 2/(j : ℝ) ≤ v :=
      (div_le_one (by linarith : 0 < (j : ℝ))).mpr hj' |>.trans hv
    rw [max_eq_right (sub_nonneg.mpr h₁)]
    have h₂ : 2*x^2 ≤ 2/j := by linarith only [hx, show 2/(j : ℝ) = 2*(1/j) by ring]
    linarith only [mul_le_mul_of_nonneg_right h₂ hl.le, div_le_div_of_nonneg_right
      (show θ*r ≤ 1-m by linarith) (sq_nonneg (1+l/2))]
  have hr₀ : r = 0 := by by_contra hn; exact h (hr' (lt_of_le_of_ne hr (Ne.symm hn)))
  rw [show j=1 by omega, Nat.cast_one, div_one, max_eq_left (sub_nonpos.mpr hv'),
    hr₀, mul_zero, mul_zero, zero_div, sub_zero, sub_zero]
  have h₁ : (imbalance x+1-v)*l ≤ (1-m)/(1+l/2)^2 := by
    rw [le_div_iff₀ (by positivity : 0 < (1+l/2)^2)]
    have ht := (le_div_iff₀ (add_pos_of_pos_of_nonneg hs hK)).mpr hslack
    rw [← mul_div_assoc] at hcost
    linarith only [ht, hcost]
  have h₂ : 2*x^2-1 ≤ imbalance x := le_max_right _ _
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hl.le]

theorem rational_uniform (hl : 0 < l) (hm : 0 ≤ m) (hm' : m ≤ 1) (hx : x^2 ≤ 1) :
    1-l/((1+2*x^2)*l+m/(1+l*m/2)) ≤ 1-l/(3*l+1/(1+l/2)) := by
  refine sub_le_sub_left (div_le_div_of_nonneg_left hl.le (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hl.le) ?_)) _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end
end SubGaussian.UnitLower
