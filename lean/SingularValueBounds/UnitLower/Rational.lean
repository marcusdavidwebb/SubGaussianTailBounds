import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Scalar inequality for the mixed moment of the corrected denominator -/

namespace SubGaussian.UnitLower

private lemma mixed_polynomial (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ 0.1 + 0.16*z - 0.65*z^2 + z^4/6 + 0.37*z^5 + 0.21*z^6 := by
  -- The remainder on division by (z−2/3)² has positive coefficients.
  have h : 0 ≤ (z-2/3)^2 *
      (589/2700 + 217*z/225 + 47*z^2/50 + 13*z^3/20 + 21*z^4/100) +
      37/12150 + z/45 := by positivity
  linarith only [h]

private lemma mixed_discriminant {R z : ℝ} (hz : 0 ≤ z) (he : R = z^4) :
    let P := 0.1 + R/3 + R^2/6
    let H := 0.1 + R/6 + R^2/18
    let W := 0.65*z^2
    let c := 0.08*z + 0.185*z^5
    c^2 ≤ P*W*H ∧ (1-R/3)*W ≤ (1+R/3)*H + 2*c := by
  subst R
  dsimp only
  constructor
  · linarith only [show 0 ≤ z^2 by positivity, show 0 ≤ z^6 by positivity,
      show 0 ≤ z^10 by positivity, show 0 ≤ z^14 by positivity, show 0 ≤ z^18 by positivity]
  · linarith only [mixed_polynomial z hz, show 0 ≤ z^4 by positivity,
      show 0 ≤ z^6 by positivity, show 0 ≤ z^8 by positivity, show 0 ≤ z^12 by positivity]

private lemma mixed_rational {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    let K := t^2+(1+R/3)*t+0.65*Real.sqrt R
    (t+1+R/6) * ((1-R/3)*K-t^2) ≤ 1.1*K := by
  intro K
  let z := Real.sqrt (Real.sqrt R)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz₂ : z^2 = Real.sqrt R := Real.sq_sqrt (Real.sqrt_nonneg _)
  have he : R = z^4 := by rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hz₂, Real.sq_sqrt hR]
  let P := 0.1 + R/3 + R^2/6
  let H := 0.1 + R/6 + R^2/18
  let W := 0.65*z^2
  let c := 0.08*z + 0.185*z^5
  obtain ⟨h₁, h₂⟩ : c^2 ≤ P*W*H ∧ (1-R/3)*W ≤ (1+R/3)*H + 2*c :=
    mixed_discriminant hz he
  have hp : 0 < P := by unfold P; positivity
  have ham : 2*c*t ≤ P*t^2 + W*H := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [sq_nonneg (P*t-c), h₁]
  have hlin := mul_le_mul_of_nonneg_right h₂ ht
  unfold K
  rw [← hz₂]
  dsimp only [c, P, W, H] at ham hlin
  linarith only [ham, hlin, show 0 ≤ R*t^3 by positivity]

/-- An upper bound for the fraction of the worst eigenvalue still paid
after the mixed moment correction. -/
theorem mixed_fraction {R b y ρ p H : ℝ}
    (hR : 0 ≤ R) (hb : 0 < b) (hy : 0 < y)
    (hρ : 0 < ρ) (hp : 0 < p) (hH : 0 < H)
    (hc : b*ρ ≤ b*y + p*(1+R/6))
    (hd : b^2*H ≤ (b*y)^2 + p*(1+R/3)*b*y + p^2*(0.65*Real.sqrt R)) :
    b*(1 - y^2/H - R/3) ≤ 1.1*p/ρ := by
  let t := b*y/p
  let K := t^2+(1+R/3)*t+0.65*Real.sqrt R
  have ht : 0 < t := by unfold t; positivity
  have hk : 0 < K := by unfold K; positivity
  have hk' : b^2*H ≤ p^2*K := by
    refine hd.trans_eq ?_
    unfold K t
    field_simp
  have hc' : b*ρ/p ≤ t+1+R/6 := by
    unfold t
    field_simp
    linarith
  have hf : t^2/K ≤ y^2/H := by
    rw [div_le_div_iff₀ hk hH]
    unfold t
    field_simp
    linarith only [hk']
  by_cases hn : 1-y^2/H-R/3 ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hb.le hn).trans (by positivity)
  apply le_of_mul_le_mul_right _ hρ
  rw [div_mul_cancel₀ _ hρ.ne']
  have h' : (b*ρ/p)*(1-y^2/H-R/3) ≤ 1.1 := by
    refine (mul_le_mul hc' (by linarith : 1-y^2/H-R/3 ≤ 1-R/3-t^2/K)
      (le_of_not_ge hn) (by positivity)).trans ?_
    apply le_of_mul_le_mul_right _ hk
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hk.ne']
    exact mixed_rational hR ht.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at h'
  linarith

end SubGaussian.UnitLower
