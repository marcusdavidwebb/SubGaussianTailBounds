import SingularValueBounds.UnitLower.Cover

/-! # The four displacement bands and their deterministic row slack -/

namespace SubGaussian.UnitLower.Check

open Set

def domain : Box := ⟨point 1666666, point 450000000, point 63000000, point 1000000000⟩

def band₁ : Band := ⟨point 0, point 300000000, point 1100000000, point 1040000000⟩
def band₂ : Band := ⟨point 300000000, point 650000000, point 700000000, point 1100000000⟩
def band₃ : Band := ⟨point 650000000, point 800000000, point 600000000, point 1200000000⟩
def band₄ : Band := ⟨point 800000000, point 1250000000, point 600000000, point 1300000000⟩

structure Valid (γ v z : ℝ) : Prop where
  positive : 0 < γ
  range : v ∈ Icc (1:ℝ) 2
  cost : ∃ R : ℝ, 1.38*(γ*z)*(1+γ*z/5.3)^2 ≤ R ∧
    ∀ q : ℝ, (q+1-v)*R ≤ slack q

private lemma sufficient {γ v z Z R : ℝ}
    (hZ : 0 < Z) (hz : 0 ≤ z) (hz' : z ≤ Z) (hg : 0 < γ) (hv : v ∈ Icc (1:ℝ) 2)
    (hR : 1.38*(γ*Z)*(1+γ*Z/5.3)^2 ≤ R)
    (hdisc : (R-0.35)^2 ≤ 4*0.65*(v-1)*R) :
    Valid γ v z := by
  have h₁ : 0 ≤ γ*z := by positivity
  have h₂ : 0 ≤ 1+γ*z/5.3 := by positivity
  refine ⟨hg,hv,R,le_trans ?_ hR,?_⟩
  · gcongr
  · intro q
    unfold slack
    linarith only [hdisc, sq_nonneg (2*0.65*q-(R-0.35))]

lemma select_band {ν θ z : ℝ} (hB : InBox domain ν θ) (hz : 0 < z) (hz' : z ≤ 1.25)
    (h₁ : Covered band₁ domain) (h₂ : Covered band₂ domain)
    (h₃ : Covered band₃ domain) (h₄ : Covered band₄ domain) :
    Survives ν θ z ∨ ∃ γ v, Valid γ v z ∧ Passes ν θ z γ v := by
  rcases le_or_gt z 0.30 with h₁' | h₁'
  · have hs := h₁ (z := z) hB (by norm_num [band₁]; constructor <;> linarith)
    refine Or.imp_right (fun he => ⟨band₁.gamma.val,band₁.variance.val,?_,he⟩) hs
    exact sufficient (R := 0.514) (by norm_num) hz.le h₁'
      (by norm_num [band₁]) (by norm_num [band₁])
      (by norm_num [band₁]) (by norm_num [band₁])
  rcases le_or_gt z 0.65 with h₂' | h₂'
  · have hs := h₂ (z := z) hB (by norm_num [band₂]; constructor <;> linarith)
    refine Or.imp_right (fun he => ⟨band₂.gamma.val,band₂.variance.val,?_,he⟩) hs
    exact sufficient (R := 0.741) (by norm_num) hz.le h₂'
      (by norm_num [band₂]) (by norm_num [band₂])
      (by norm_num [band₂]) (by norm_num [band₂])
  rcases le_or_gt z 0.8 with h₃' | h₃'
  · have hs := h₃ (z := z) hB (by norm_num [band₃]; constructor <;> linarith)
    refine Or.imp_right (fun he => ⟨band₃.gamma.val,band₃.variance.val,?_,he⟩) hs
    exact sufficient (R := 0.792) (by norm_num) hz.le h₃'
      (by norm_num [band₃]) (by norm_num [band₃])
      (by norm_num [band₃]) (by norm_num [band₃])
  have hs := h₄ (z := z) hB (by norm_num [band₄]; constructor <;> linarith)
  refine Or.imp_right (fun he => ⟨band₄.gamma.val,band₄.variance.val,?_,he⟩) hs
  exact sufficient (R := 1.349) (by norm_num) hz.le hz'
    (by norm_num [band₄]) (by norm_num [band₄])
    (by norm_num [band₄]) (by norm_num [band₄])

lemma Valid.row_slack {γ v z θ L T N X : ℝ} (h : Valid γ v z)
    (hz : 0 < z) (hN : 2.23 ≤ N) (hX : N+0.42 < X)
    (hθ : θ = (N+0.42)/X) (hT : θ ≤ T) (hL : L ∈ Icc (0:ℝ) 1)
    {s q : ℝ} (hs : s ∈ Icc 1 N) (hq : q ∈ Icc (0:ℝ) 1) :
    let l := γ*z/X
    (q+1-v)*l*(1+l/2)^2*(s+height T L s) ≤
      θ*(height T L s-mixedEnvelope θ s q) := by
  intro l
  have hg := h.positive
  have hx : 0 < X := by linarith
  have hθ₀ : 0 < θ := by rw [hθ]; exact div_pos (by linarith) hx
  have hl : 0 < l := by unfold l; positivity
  have hsl := slack_nonneg hq.1
  have hkh : envelope θ s ≤ height T L s := dominates hT hs.1
  have hco : slack q ≤ height T L s-mixedEnvelope θ s q := by
    unfold mixedEnvelope
    linarith only [hkh, show min (envelope θ s-slack q)
      (halfRoot*(1-q/2-q^2)+1.1*(1-q/2)*θ/s) ≤ envelope θ s-slack q from min_le_left _ _]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hco hθ₀.le)
  have hk := height_bounds (T := T) hL hs.1
  have hks : 0 ≤ s+height T L s := by linarith only [hs.1,hL.1,hk.1]
  by_cases ht : 0 ≤ q+1-v
  · obtain ⟨R,hR,hqR⟩ := h.cost
    have hcap : s+height T L s ≤ 1.38*(N+0.42) := by
      linarith only [hs.2,hk.2.2,val_P,hN]
    have hl₁ : l/2 ≤ γ*z/5.3 := by
      unfold l
      rw [show γ*z/X/2 = γ*z/(X*2) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have he : l*(1+l/2)^2*(s+height T L s) ≤ θ*R := by
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1 : ℝ)) hl₁) 2) hl.le)
        hcap hks (by positivity)
      refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hR hθ₀.le))
      rw [hθ]
      unfold l
      exact le_of_eq (by ring)
    linarith only [mul_le_mul_of_nonneg_left he ht, mul_le_mul_of_nonneg_left (hqR q) hθ₀.le]
  · linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht)
      (show 0 ≤ l*(1+l/2)^2*(s+height T L s) by positivity), mul_nonneg hθ₀.le hsl]

end SubGaussian.UnitLower.Check
