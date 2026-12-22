import SingularValueBounds.GeneralUpper.MomSpectral

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1300000

def entropyRemainder (s x : ℝ) : ℝ := -Real.log (1-2*s*x)-2*s*x

lemma entropyRemainder_nonneg {s x : ℝ} (hg : 0 < 1-2*s*x) :
    0 ≤ entropyRemainder s x := by
  unfold entropyRemainder
  linarith only [Real.log_le_sub_one_of_pos hg]

lemma entropyRemainder_hasDerivAt {s x : ℝ} (hg : 0 < 1-2*s*x) :
    HasDerivAt (entropyRemainder s) (4*s^2*x/(1-2*s*x)) x := by
  unfold entropyRemainder
  have hf : HasDerivAt (fun y : ℝ => 2*s*y) (2*s) x := by
    simpa only [id_eq,mul_one] using! (hasDerivAt_id x).const_mul (2*s)
  have hg' : HasDerivAt (fun y : ℝ => 1-2*s*y) (-(2*s)) x := by
    simpa only [Pi.sub_apply,zero_sub] using! (hasDerivAt_const x (1:ℝ)).sub hf
  convert! (hg'.log hg.ne').neg.sub hf using 1
  change 4*s^2*x/(1-2*s*x) = -(-(2*s)/(1-2*s*x))-2*s
  generalize hD : 1-2*s*x = D at hg ⊢
  field_simp [hg.ne']
  rw [← hD]
  ring

lemma entropyRemainder_pos {s x : ℝ} (hs : 0 < s) (hx : 0 < x) (hg : 0 < 1-2*s*x) :
    0 < entropyRemainder s x := by
  have hne : 1-2*s*x ≠ 1 := by nlinarith only [mul_pos hs hx]
  have h := Real.log_lt_sub_one_of_pos hg hne
  unfold entropyRemainder
  linarith

lemma entropyRemainder_transfer {a s d x : ℝ} (ha : 0 < a) (has : a ≤ s) (hd : 0 < d)
    (hds : 2*s*d < 1) (hx : 0 ≤ x) (hxd : x ≤ d) :
    entropyRemainder s x ≤ entropyRemainder s d/entropyRemainder a d * entropyRemainder a x := by
  have hs := ha.trans_le has
  have hsg (y : ℝ) (hy : y ∈ Icc 0 d) : 0 < 1-2*s*y := by
    nlinarith only [hds, mul_le_mul_of_nonneg_left hy.2 hs.le]
  have hag (y : ℝ) (hy : y ∈ Icc 0 d) : 0 < 1-2*a*y := by
    linarith only [hsg y hy, mul_le_mul_of_nonneg_right has hy.1]
  let r := (s/a)^2*(1-2*a*x)/(1-2*s*x)
  let F := fun y => r*entropyRemainder a y-entropyRemainder s y
  let G := fun y => r*(4*a^2*y/(1-2*a*y)) - 4*s^2*y/(1-2*s*y)
  have hr : 0 ≤ r := by unfold r; positivity [hsg x ⟨hx,hxd⟩,hag x ⟨hx,hxd⟩]
  have hG (y : ℝ) (hy : y ∈ Icc 0 d) :
      G y = (8*s^2*y*(s-a))/((1-2*s*x)*(1-2*s*y)*(1-2*a*y))*(x-y) := by
    unfold G r
    have h1 := (hsg x ⟨hx,hxd⟩).ne'
    have h2 := (hsg y hy).ne'
    have h3 := (hag y hy).ne'
    generalize hX : 1-2*s*x = X at h1 ⊢
    generalize hY : 1-2*s*y = Y at h2 ⊢
    generalize hZ : 1-2*a*y = Z at h3 ⊢
    field_simp [ha.ne', h1, h2, h3]
    rw [← hX,← hY,← hZ]
    ring
  have hG0 (y : ℝ) (hy : y ∈ Icc 0 d) :
      0 ≤ (8*s^2*y*(s-a))/((1-2*s*x)*(1-2*s*y)*(1-2*a*y)) := by
    have hy0 := hy.1
    have hsa := sub_nonneg.mpr has
    positivity [hsg x ⟨hx,hxd⟩,hsg y hy,hag y hy]
  have hder (y : ℝ) (hy : y ∈ Icc 0 d) : HasDerivAt F (G y) y := by
    exact (((entropyRemainder_hasDerivAt (hag y hy)).const_mul r).sub
      (entropyRemainder_hasDerivAt (hsg y hy)))
  have hmono : MonotoneOn F (Icc 0 x) := by
    have hsub : Icc 0 x ⊆ Icc 0 d := Icc_subset_Icc_right hxd
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · intro y hy
      exact (hder y (hsub hy)).continuousAt.continuousWithinAt
    · intro y hy
      exact (hder y (hsub (interior_subset hy))).hasDerivWithinAt
    · intro y hy
      have hh := interior_subset hy
      rw [hG y (hsub hh)]
      exact mul_nonneg (hG0 y (hsub hh)) (sub_nonneg.mpr hh.2)
  have hanti : AntitoneOn F (Icc x d) := by
    have hsub : Icc x d ⊆ Icc 0 d := Icc_subset_Icc_left hx
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    · intro y hy
      exact (hder y (hsub hy)).continuousAt.continuousWithinAt
    · intro y hy
      exact (hder y (hsub (interior_subset hy))).hasDerivWithinAt
    · intro y hy
      have hh := interior_subset hy
      rw [hG y (hsub hh)]
      exact mul_nonpos_of_nonneg_of_nonpos (hG0 y (hsub hh)) (sub_nonpos.mpr hh.1)
  have h1 := hmono (show (0:ℝ) ∈ Icc 0 x from ⟨le_rfl,hx⟩)
    (show x ∈ Icc 0 x from ⟨hx,le_rfl⟩) hx
  have h2 := hanti (show x ∈ Icc x d from ⟨le_rfl,hxd⟩)
    (show d ∈ Icc x d from ⟨hxd,le_rfl⟩) hxd
  have hax : 0 ≤ entropyRemainder a x := entropyRemainder_nonneg (hag x ⟨hx,hxd⟩)
  have had : 0 < entropyRemainder a d := entropyRemainder_pos ha hd (hag d ⟨hd.le,le_rfl⟩)
  have hs0 : F 0 = 0 := by simp [F,entropyRemainder]
  rw [hs0] at h1
  have hleft : entropyRemainder s x ≤ r*entropyRemainder a x := sub_nonneg.mp h1
  have hright : r*entropyRemainder a d-entropyRemainder s d ≤
      r*entropyRemainder a x-entropyRemainder s x := h2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ had).mpr
  rcases hx.eq_or_lt with h0 | hx0
  · subst x
    simp [entropyRemainder]
  have hdx : entropyRemainder a x ≤ entropyRemainder a d := by
    have hmono : MonotoneOn (entropyRemainder a) (Icc 0 d) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      · intro y hy
        exact (entropyRemainder_hasDerivAt (hag y hy)).continuousAt.continuousWithinAt
      · intro y hy
        exact (entropyRemainder_hasDerivAt (hag y (interior_subset hy))).hasDerivWithinAt
      · intro y hy
        have hh := interior_subset hy
        positivity [hh.1,hag y hh]
    exact hmono ⟨hx,hxd⟩ ⟨hd.le,le_rfl⟩ hxd
  have hmul₁ := mul_le_mul_of_nonneg_right hleft (sub_nonneg.mpr hdx)
  have hmul₂ := mul_le_mul_of_nonneg_right hright hax
  nlinarith only [hmul₁,hmul₂]

lemma entropyRemainder_ratio_ge {a s d : ℝ} (ha : 0 < a) (has : a ≤ s)
    (hd : 0 < d) (hds : 2*s*d < 1) :
    s/a ≤ entropyRemainder s d/entropyRemainder a d := by
  have hs := ha.trans_le has
  have hsg (y : ℝ) (hy : y ∈ Icc 0 d) : 0 < 1-2*s*y := by
    nlinarith only [hds, mul_le_mul_of_nonneg_left hy.2 hs.le]
  have hag (y : ℝ) (hy : y ∈ Icc 0 d) : 0 < 1-2*a*y := by
    linarith only [hsg y hy, mul_le_mul_of_nonneg_right has hy.1]
  have had := entropyRemainder_pos ha hd (hag d ⟨hd.le,le_rfl⟩)
  apply (le_div_iff₀ had).mpr
  let F := fun y => entropyRemainder s y-(s/a)*entropyRemainder a y
  have hder (y : ℝ) (hy : y ∈ Icc 0 d) : HasDerivAt F
      (4*s^2*y/(1-2*s*y)-(s/a)*(4*a^2*y/(1-2*a*y))) y :=
    (entropyRemainder_hasDerivAt (hsg y hy)).sub
      ((entropyRemainder_hasDerivAt (hag y hy)).const_mul (s/a))
  have hmono : MonotoneOn F (Icc 0 d) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · intro y hy
      exact (hder y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hder y (interior_subset hy)).hasDerivWithinAt
    · intro y hy
      have h := interior_subset hy
      have he : 4*s^2*y/(1-2*s*y)-(s/a)*(4*a^2*y/(1-2*a*y)) =
          4*s*y*(s-a)/((1-2*s*y)*(1-2*a*y)) := by
        have h1 := (hsg y h).ne'
        have h2 := (hag y h).ne'
        generalize hY : 1-2*s*y = Y at h1 ⊢
        generalize hZ : 1-2*a*y = Z at h2 ⊢
        field_simp [ha.ne', h1, h2]
        rw [← hY,← hZ]
        ring
      rw [he]
      positivity [h.1,sub_nonneg.mpr has,hsg y h,hag y h]
  have h := hmono (show (0:ℝ) ∈ Icc 0 d from ⟨le_rfl,hd.le⟩) ⟨hd.le,le_rfl⟩ hd.le
  have he : F 0 = 0 := by simp [F,entropyRemainder]
  rw [he] at h
  exact sub_nonneg.mp h

end
end SingularValueBounds.KL.GeneralUpper
