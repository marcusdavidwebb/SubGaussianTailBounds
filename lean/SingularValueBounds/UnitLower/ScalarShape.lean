import SingularValueBounds.UnitLower.Shape

/-! # Scalar bounds on the compressed spectral moments -/

namespace SubGaussian.UnitLower

noncomputable section

def halfRoot : ℝ := Real.sqrt (1/2)
def imbalance (x : ℝ) : ℝ := max 0 (2*x^2-1)
def retained (x : ℝ) : ℝ := 1 - imbalance x / 2
def mixedCost (x b : ℝ) := x * Real.sqrt (1-x^2+b^2) + x^2*(b-x)
def slack (q : ℝ) := 0.35*q+0.65*q^2

lemma halfRoot_sq : halfRoot^2 = 1/2 := Real.sq_sqrt (by norm_num)
lemma halfRoot_nonneg : 0 ≤ halfRoot := Real.sqrt_nonneg _
lemma halfRoot_bounds : 0.707 ≤ halfRoot ∧ halfRoot ≤ 0.708 := by
  constructor <;> nlinarith [halfRoot_sq, halfRoot_nonneg]

namespace Shape

variable {s x u L b : ℝ} (h : Shape s x u L b)

include h

lemma L_nonneg : 0 ≤ L := (sq_nonneg _).trans h.hL₀
lemma L_le : L ≤ 1-x^2 := by
  linarith only [h.hL, pow_le_pow_left₀ h.hu h.hux 2]
lemma R_nonneg : 0 ≤ 1-x^2-b^2 := by linarith only [h.L_le, h.hL₀]
lemma x_le : x ≤ 1 := by nlinarith [h.L_le, h.L_nonneg]
lemma b_sq : b^2 ≤ 1/2 := by linarith only [h.hbx, h.R_nonneg]
lemma b_le : b ≤ halfRoot := le_of_sq_le_sq (h.b_sq.trans_eq halfRoot_sq.symm) halfRoot_nonneg
lemma q_bounds : 0 ≤ imbalance x ∧ imbalance x ≤ 1 := by
  unfold imbalance
  exact ⟨le_max_left _ _, max_le zero_le_one (by linarith only [h.L_le, h.L_nonneg])⟩
lemma p_bounds : 1/2 ≤ retained x ∧ retained x ≤ 1 := by
  unfold retained; constructor <;> linarith [h.q_bounds.1, h.q_bounds.2]
lemma p_pos : 0 < retained x := by linarith [h.p_bounds.1]
lemma total : L+b^2 ≤ 1 + (1-x^2-b^2)/3 := by linarith only [h.hbx, h.L_le]
lemma large_trace : 1 ≤ s*x := h.hsu.trans
  (mul_le_mul_of_nonneg_left h.hux (by linarith [h.hs]))

lemma b_gap : b ≤ halfRoot * (1-(1-x^2-b^2)/3) := by
  have hr := h.R_nonneg
  have ht : 0 ≤ 1-(1-x^2-b^2)/3 := by nlinarith [sq_nonneg x, sq_nonneg b]
  apply le_of_sq_le_sq _ (mul_nonneg halfRoot_nonneg ht)
  rw [mul_pow, halfRoot_sq]
  linarith only [sq_nonneg (1-x^2-b^2), h.hbx]

lemma small (hx : x ≤ halfRoot) : imbalance x = 0 := by
  exact max_eq_left (by linarith only [pow_le_pow_left₀ h.hx hx 2, halfRoot_sq])

omit h in
lemma large (hx : halfRoot ≤ x) : imbalance x = 2*x^2-1 := by
  exact max_eq_right (by linarith only [pow_le_pow_left₀ halfRoot_nonneg hx 2, halfRoot_sq])

lemma root_gap (hx : b ≤ x) : x-b ≥ halfRoot*(2*x^2-1 + (1-x^2-b^2)) := by
  have he : 2*halfRoot^2=1 := by linarith [halfRoot_sq]
  have ht : x+b ≤ 2*halfRoot := by
      apply le_of_sq_le_sq _ (by linarith [halfRoot_nonneg])
      nlinarith only [sq_nonneg (x-b), h.R_nonneg, halfRoot_sq]
  linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht halfRoot_nonneg) (sub_nonneg.mpr hx),
      congrArg (fun z => z*(x-b)) he]

lemma cost_linear : mixedCost x b ≤ x + (b-x)*x*(3*x+b)/2 := by
  have hl : Real.sqrt (1-x^2+b^2) ≤ 1+(b^2-x^2)/2 := by
    linarith only [Real.sq_sqrt (show 0 ≤ 1-x^2+b^2 by
      linarith only [h.R_nonneg, sq_nonneg b]),
      sq_nonneg (Real.sqrt (1-x^2+b^2)-1)]
  unfold mixedCost
  linarith only [mul_le_mul_of_nonneg_left hl h.hx]

lemma cost_max {w : ℝ} (hw : w ≤ halfRoot) (hb : b ≤ w) (hx : x ≤ w) :
    mixedCost x b ≤ w := by
  have ht : x*(3*x+b) ≤ 2 := by
    have he : x*(3*x+b) ≤ halfRoot*(3*halfRoot+halfRoot) := by
      have hx' := h.hx
      have hb' := h.hb
      have hr := halfRoot_nonneg
      gcongr
      · exact hx.trans hw
      · exact hx.trans hw
      · exact hb.trans hw
    linarith only [he, halfRoot_sq]
  rcases le_total x b with hxb | hbx
  · linarith only [h.cost_linear, hb, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hxb)]
  · linarith only [h.cost_linear, hx, mul_nonneg (sub_nonneg.mpr hbx)
      (mul_nonneg h.hx (by linarith [h.hb, h.hx] : 0 ≤ 3*x+b))]

private lemma small_cost (hx : x ≤ halfRoot) :
    mixedCost x b ≤ halfRoot * (1-(1-x^2-b^2)/3) := by
  rcases le_total x b with hxb | hbx
  · exact (h.cost_max h.b_le le_rfl hxb).trans h.b_gap
  by_cases hs : x ≤ halfRoot/3
  · linarith only [h.cost_max hx hbx le_rfl, hs, halfRoot_nonneg,
      mul_nonneg halfRoot_nonneg (sq_nonneg x), mul_nonneg halfRoot_nonneg (sq_nonneg b)]
  have h0 : x ≤ halfRoot * (1-(1-x^2-x^2)/3) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ 1-halfRoot*x*2/3-2*halfRoot^2/3 by
        linarith only [mul_le_mul_of_nonneg_left hx halfRoot_nonneg, halfRoot_sq]),
      congrArg (fun z => z*halfRoot) halfRoot_sq]
  have h1 : halfRoot*(x+b)/3 ≤ x*(3*x+b)/2 := by
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hs)
      (add_nonneg h.hx h.hb), mul_nonneg h.hx (sub_nonneg.mpr hbx)]
  linarith only [h.cost_linear, h0, mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hbx)]

private lemma large_cost (hx : halfRoot ≤ x) :
    mixedCost x b ≤ halfRoot * (retained x - imbalance x^2 - (1-x^2-b^2)/3) := by
  let q := imbalance x
  have hq : q = 2*x^2-1 := large hx
  have ht : x*Real.sqrt (1-x^2+b^2) ≤ halfRoot*(1-q^2/2) := by
    have hq' : q^2 ≤ 1 := pow_le_one₀ h.q_bounds.1 h.q_bounds.2
    apply le_of_sq_le_sq _ (mul_nonneg halfRoot_nonneg (by linarith))
    rw [mul_pow, mul_pow, halfRoot_sq, Real.sq_sqrt (by
      linarith only [h.R_nonneg, sq_nonneg b]), hq]
    linarith only [mul_nonneg (sq_nonneg x) h.R_nonneg, sq_nonneg ((2*x^2-1)^2)]
  have hg := h.root_gap (h.b_le.trans hx)
  have hr := mul_le_mul_of_nonneg_left hg (sq_nonneg x)
  have hxx : 1/2 ≤ x^2 := by linarith only [pow_le_pow_left₀ halfRoot_nonneg hx 2, halfRoot_sq]
  unfold mixedCost retained
  change x*_ + _ ≤ halfRoot*(1-q/2-q^2-_)
  rw [hq] at ht ⊢
  linarith only [ht, hr, mul_nonneg (mul_nonneg halfRoot_nonneg h.R_nonneg) (sub_nonneg.mpr hxx),
    mul_nonneg halfRoot_nonneg h.R_nonneg]

theorem cost_bound :
    mixedCost x b ≤ halfRoot * (retained x - imbalance x^2 - (1-x^2-b^2)/3) := by
  rcases le_total x halfRoot with hx | hx
  · simpa [retained, h.small hx] using h.small_cost hx
  · exact h.large_cost hx

lemma b_retained : b ≤ halfRoot * retained x := by
  rcases le_total x halfRoot with hx | hx
  · simpa [retained, h.small hx] using h.b_le
  apply le_of_sq_le_sq _ (mul_nonneg halfRoot_nonneg h.p_pos.le)
  rw [mul_pow, halfRoot_sq, retained, large hx]
  linarith only [h.R_nonneg, sq_nonneg (2*x^2-1)]

lemma upper_sum : x+b ≤ 2*halfRoot := by
  apply le_of_sq_le_sq _ (by linarith [halfRoot_nonneg])
  nlinarith only [sq_nonneg (x-b), h.R_nonneg, halfRoot_sq]

lemma A_bounds : L+b^2 ≤ 1.5-x^2 ∧ L+b^2 ≤ 2*(1-x^2) := by
  constructor <;> linarith only [h.L_le, h.b_sq, h.R_nonneg]

lemma variance_scale :
    (1+2*x^2)*(L+b^2) ≤ 2 ∧
    2*b^2*(L+b^2)*(150/8+1050/8*x^2) ≤ 9.2^2 := by
  let w := 150/8+1050/8*x^2
  have hw : 0 ≤ w := by unfold w; positivity
  have ha := h.L_nonneg
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.A_bounds.1
      (by positivity : 0 ≤ 1+2*x^2), sq_nonneg (x^2-1/2)]
  rcases le_total (x^2) (1/2) with hx | hx
  · have h0 : 2*b^2*(L+b^2) ≤ 1.5-x^2 := by
      linarith only [h.A_bounds.1, mul_le_mul_of_nonneg_right h.b_sq
        (show 0 ≤ L+b^2 by positivity)]
    unfold w at *
    linarith only [mul_le_mul_of_nonneg_right h0 hw, hx, sq_nonneg (x^2-1/2)]
  · have h0 : 2*b^2*(L+b^2) ≤ 4*(1-x^2)^2 := by
      linarith only [mul_le_mul (show b^2 ≤ 1-x^2 by linarith [h.R_nonneg]) h.A_bounds.2
        (show 0 ≤ L+b^2 by positivity) (by linarith [h.L_nonneg, h.L_le])]
    unfold w at *
    linarith only [mul_le_mul_of_nonneg_right h0 hw, mul_nonneg
      (sub_nonneg.mpr hx) (show 0 ≤ (1-x^2)*(150/8+1050/8*x^2) by
        exact mul_nonneg (by linarith [h.L_nonneg, h.L_le]) hw),
      sq_nonneg (x^2-1/2), hx]

end Shape
end
end SubGaussian.UnitLower
