import SingularValueBounds.UnitLower.ScalarShape

/-! # The uniform and small-trace envelopes -/

namespace SubGaussian.UnitLower

noncomputable section

lemma slack_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ slack q := by unfold slack; positivity

namespace Shape

variable {s x u L b ρ : ℝ} (h : Shape s x u L b)

include h

lemma u_le : u ≤ 1 := h.hux.trans h.x_le
private lemma gap_large (hx : halfRoot ≤ x) :
    b-u + 2*x*Real.sqrt (L+b^2) ≤ 2*halfRoot-halfRoot*(imbalance x+imbalance x^2) := by
  have hx' : 1/2 ≤ x^2 := by linarith only [halfRoot_sq, pow_le_pow_left₀ halfRoot_nonneg hx 2]
  let A := Real.sqrt (L+b^2)
  let B := Real.sqrt (1-x^2+b^2)
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hA : A^2 = L+b^2 := Real.sq_sqrt (add_nonneg h.L_nonneg (sq_nonneg _))
  have hB : B^2 = 1-x^2+b^2 := Real.sq_sqrt (by linarith only [h.R_nonneg, sq_nonneg b])
  have hax : A ≤ 2*x*u := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith [h.hx]) h.hu)
    linarith only [hA, h.hL, h.hL₀, hx', mul_le_mul_of_nonneg_right hx' (sq_nonneg u)]
  have hbx : B ≤ 2*x*x := by
    apply le_of_sq_le_sq _ (by nlinarith)
    nlinarith only [hB, h.R_nonneg, hx', sq_nonneg (2*x^2-1)]
  have hsub : x-u ≤ 2*x*(B-A) := by
    by_cases h₀ : A+B = 0
    · have he : x^2 = u^2 := by
        linarith only [hA, hB, h.hL, show A^2=0 by rw [show A=0 by linarith, zero_pow (by decide : 2 ≠ 0)],
          show B^2=0 by rw [show B=0 by linarith, zero_pow (by decide : 2 ≠ 0)]]
      rw [show B-A=0 by linarith, mul_zero]
      linarith [le_of_sq_le_sq he.le h.hu]
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h₀))
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hax hbx) (sub_nonneg.mpr h.hux),
      congrArg (fun y => 2*x*y) hA, congrArg (fun y => 2*x*y) hB,
      congrArg (fun y => 2*x*y) h.hL]
  have hmain : x*B ≤ halfRoot*(1-imbalance x^2/2) := by
    have hq : imbalance x^2 ≤ 1 := pow_le_one₀ h.q_bounds.1 h.q_bounds.2
    apply le_of_sq_le_sq _ (mul_nonneg halfRoot_nonneg (by linarith))
    rw [mul_pow, mul_pow, hB, halfRoot_sq, large hx]
    linarith only [mul_nonneg (sq_nonneg x) h.R_nonneg, sq_nonneg ((2*x^2-1)^2)]
  have hg := h.root_gap (h.b_le.trans hx)
  rw [large hx] at hmain ⊢
  change b-u+2*x*A ≤ _
  linarith only [hsub, hmain, hg, mul_nonneg halfRoot_nonneg h.R_nonneg]

lemma width :
    2*halfRoot-halfRoot*(imbalance x+imbalance x^2) + slack (imbalance x) ≤
      min s (2*halfRoot) := by
  let q := imbalance x
  have hq : 0 ≤ q := h.q_bounds.1
  have hq' : q ≤ 1 := h.q_bounds.2
  have hs := h.hs
  have hr := halfRoot_bounds.1
  have hsmall : slack q ≤ (q+q^2)/2 := by unfold slack; nlinarith
  have hp : 0 ≤ (halfRoot-1/2)*(q+q^2) :=
    mul_nonneg (by linarith) (by positivity)
  suffices hw : 2*halfRoot - s ≤ (halfRoot-1/2)*(q+q^2) by
    change 2*halfRoot-halfRoot*(q+q^2) + slack q ≤ _
    exact le_min (by linarith) (by linarith)
  by_cases hle : 2*halfRoot ≤ s
  · linarith
  have ht : (1-q) ≤ (s^2-1)^2 := by
    have h' : 2*x^2-1 ≤ q := le_max_right _ _
    linarith only [h.hsx, h']
  have hz : 2-s^2 ≤ (q+q^2)/2 := by
    have h₁ : (1-(q+q^2)/2)^2 ≤ 1-q := by
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg q)
        (sub_nonneg.mpr hq')) (show 0 ≤ q+3 by positivity)]
    have h₂ := le_of_sq_le_sq (h₁.trans ht) (by nlinarith : 0 ≤ s^2-1)
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*halfRoot+1 by linarith)
  linarith only [hz, halfRoot_sq, mul_nonneg (sub_nonneg.mpr hs)
    (sub_nonneg.mpr (le_of_not_ge hle)), congrArg (fun z => z*(q+q^2)) halfRoot_sq]

lemma second_short (hρ : s ≤ ρ) :
    (ρ+b-u)^2 + 2*(L+b^2) ≤ (ρ+halfRoot*retained x+0.6*retained x/ρ)^2 := by
  have hρ₀ := (zero_lt_one.trans_le h.hs).trans_le hρ
  have hρu : 1 ≤ ρ*u := h.hsu.trans (mul_le_mul_of_nonneg_right hρ h.hu)
  have hcoef : (b-u)^2 + 2*(L+b^2) ≤ 2 + 1.2*retained x := by
    rcases le_total x halfRoot with hx | hx
    · rw [retained, h.small hx]
      have hf : (b-u)^2 ≤ 1/2 := by
        have h₁ : b-u ≤ halfRoot := by linarith [h.b_le, h.hu]
        have h₂ : -halfRoot ≤ b-u := by linarith [h.hux, h.hb]
        linarith only [halfRoot_sq, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
      linarith only [hf, h.total, sq_nonneg x, sq_nonneg b]
    · rw [retained, large hx]
      have hf : (b-u)^2 ≤ 1 := by nlinarith [h.hb, h.hu, h.b_le, h.u_le, halfRoot_bounds.2]
      linarith only [hf, h.A_bounds.2, pow_le_pow_left₀ halfRoot_nonneg hx 2, halfRoot_sq]
  have hp := h.p_pos
  have h₁ : 0 ≤ halfRoot*retained x := mul_nonneg halfRoot_nonneg hp.le
  have h₂ : 0.6*retained x/ρ*ρ = 0.6*retained x := div_mul_cancel₀ _ hρ₀.ne'
  linarith only [hcoef, hρu, mul_le_mul_of_nonneg_left h.b_retained hρ₀.le, h₂,
    sq_nonneg (halfRoot*retained x+0.6*retained x/ρ)]

lemma second_uniform (hρ : s ≤ ρ) :
    (ρ+b-u)^2 + 2*(L+b^2) ≤ (ρ+min s (2*halfRoot))^2 := by
  have hρ₁ := h.hs.trans hρ
  have hρ₀ := zero_lt_one.trans_le hρ₁
  rcases le_total x halfRoot with hx | hx
  · have hh := h.second_short hρ
    have hmin := h.width
    simp only [retained, h.small hx, slack] at hh hmin
    norm_num at hh hmin
    have hdiv : 0.6/ρ ≤ halfRoot := by
      rw [div_le_iff₀ hρ₀]
      linarith only [halfRoot_bounds.1, mul_le_mul_of_nonneg_left hρ₁ halfRoot_nonneg]
    rw [min_eq_right hmin]
    refine hh.trans (pow_le_pow_left₀ ?_ ?_ 2) <;> linarith [halfRoot_nonneg, div_pos (by norm_num : (0 : ℝ)<0.6) hρ₀]
  have ht := (h.gap_large hx).trans ((le_add_of_nonneg_right
    (slack_nonneg h.q_bounds.1)).trans h.width)
  have hd : 0 ≤ ρ+b-u := by linarith [h.hb, h.u_le]
  have hs : 0 ≤ 2*x*Real.sqrt (L+b^2) := mul_nonneg
    (by linarith [h.hx]) (Real.sqrt_nonneg _)
  have he : (2*x*Real.sqrt (L+b^2))^2 = 4*x^2*(L+b^2) := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg h.L_nonneg (sq_nonneg _))]; ring
  refine le_trans ?_ (pow_le_pow_left₀ (add_nonneg hd hs) (by linarith only [ht]) 2)
  linarith only [he, mul_nonneg hd hs, mul_le_mul_of_nonneg_right
    (show 1/2 ≤ x^2 by linarith only [pow_le_pow_left₀ halfRoot_nonneg hx 2, halfRoot_sq])
    (add_nonneg h.L_nonneg (sq_nonneg b))]

lemma mixed_uniform {E : ℝ}
    (hD : E ≤ ρ+b+mixedCost x b) (hcs : E ≤ ρ+b-u+2*x*Real.sqrt (L+b^2)) :
    E ≤ ρ + min s (2*halfRoot) - slack (imbalance x) := by
  rcases le_total x halfRoot with hx | hx
  · have he := h.width
    simp only [h.small hx] at he ⊢
    linarith only [hD, h.cost_max le_rfl h.b_le hx, h.b_le, he]
  · linarith only [hcs, h.gap_large hx, h.width]

lemma short_slack : halfRoot*(retained x-imbalance x^2) ≤ halfRoot-slack (imbalance x) := by
  unfold slack retained
  linarith only [mul_le_mul_of_nonneg_right halfRoot_bounds.1 h.q_bounds.1,
    mul_le_mul_of_nonneg_right halfRoot_bounds.1 (sq_nonneg (imbalance x)),
    h.q_bounds.1, sq_nonneg (imbalance x)]

lemma centred_cost :
    x*Real.sqrt (1-x^2) - x^3 ≤ 0.315 - slack (imbalance x) := by
  have hx := h.hx
  have hh : 0 ≤ 1-x^2 := h.L_nonneg.trans h.L_le
  let w := Real.sqrt (1-x^2)
  have hw : w^2 = 1-x^2 := Real.sq_sqrt hh
  rcases le_total x halfRoot with ht | ht
  · rw [h.small ht, slack]
    have hw' : w ≤ 1-x^2/2 := by linarith only [sq_nonneg (w-1), hw]
    change x*w-x^3 ≤ _
    linarith only [mul_le_mul_of_nonneg_left hw' hx,
      mul_nonneg (sq_nonneg (x-0.4714)) (by positivity : 0 ≤ x+2*0.4714), h.x_le]
  let q := imbalance x
  have hq : q = 2*x^2-1 := large ht
  have hq₀ : 0 ≤ q := h.q_bounds.1
  have hq₁ : q ≤ 1 := h.q_bounds.2
  have hlin : x*w ≤ 1/2-q^2/4 := by
    apply le_of_sq_le_sq _ (by nlinarith)
    rw [mul_pow, hw, hq]
    linarith only [sq_nonneg ((2*x^2-1)^2)]
  have hc : 0.35*(1+1.5*q+0.25*q^2) ≤ x^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul, show (3 : ℕ)*2 = 2*3 by decide, pow_mul, show x^2 = (1+q)/2 by linarith]
    linarith only [mul_nonneg (pow_nonneg hq₀ 3) (sub_nonneg.mpr hq₁),
      pow_nonneg hq₀ 3, sq_nonneg q, hq₀]
  change x*w-x^3 ≤ 0.315-slack q
  unfold slack
  linarith only [hc, hlin, mul_nonneg hq₀ (sub_nonneg.mpr hq₁), hq₁]

lemma second_large {y UY : ℝ} (hρ : 0 < ρ) (hy : b*y=b*(ρ-u)-L)
    (huy : y-2*x*Real.sqrt (L-b^2) ≤ UY) :
    (ρ+b-u)^2 + 2*(L+b^2) - 7/4*b*UY ≤ (ρ+0.315+12/ρ)^2 := by
  have hb' : b ≤ 1 := h.b_le.trans (by linarith [halfRoot_bounds.2])
  have hd : (b-u)^2 ≤ 1 := by nlinarith [h.hb, h.hu, h.u_le]
  have hL : L ≤ 1 := by nlinarith [h.L_le]
  have he : 2*b*x*Real.sqrt (L-b^2) ≤ 2 := by
    have h₁ := mul_le_one₀ hb' h.hx h.x_le
    have h₂ : Real.sqrt (L-b^2) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩
    linarith only [mul_le_one₀ h₁ (Real.sqrt_nonneg _) h₂]
  have hdiv : 12/ρ*ρ = 12 := div_mul_cancel₀ _ hρ.ne'
  linarith only [hdiv, hd, hL, h.b_sq, hy, he, mul_le_mul_of_nonneg_left huy h.hb,
    mul_le_one₀ hb' h.hu h.u_le, mul_le_mul_of_nonneg_left hb' hρ.le, mul_nonneg hρ.le h.hu,
    sq_nonneg (0.315+12/ρ), hρ]

end Shape
end
end SubGaussian.UnitLower
