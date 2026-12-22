import SingularValueBounds.GeneralUpper.MomLogTransfer
import SingularValueBounds.GeneralUpper.MomOperator

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma spectralLogCost_remainder {x : ι → ℝ} (h2 : ∑ i,x i^2=1) (s : ℝ) :
    spectralLogCost s x =
      (∑ i, entropyRemainder s (normalizedUpperEigenvalue x i))/2-s*normalizedUpperMean x := by
  unfold spectralLogCost entropyRemainder
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    normalized_comparison_trace h2]
  ring

omit [DecidableEq ι] in
lemma spectralLogCost_transfer {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i,x i^2=1)
    {a s d m J R : ℝ} (ha : 0 < a) (has : a ≤ s) (hd : 0 < d)
    (hds : 2*s*d < 1) (hc : ∀ i, normalizedUpperEigenvalue x i ≤ d)
    (hm : normalizedUpperMean x ≤ m) (hJ : spectralLogCost a x ≤ J)
    (hR : entropyRemainder s d/entropyRemainder a d ≤ R) (hJm : 0 ≤ J+a*m) :
    (∀ i, 0 < 1-2*s*normalizedUpperEigenvalue x i) ∧
      spectralLogCost s x ≤ R*(J+a*m)-s*m := by
  have hs := ha.trans_le has
  let r := entropyRemainder s d/entropyRemainder a d
  have hr' : s/a ≤ r := entropyRemainder_ratio_ge ha has hd hds
  have hr : 0 ≤ r := (div_nonneg hs.le ha.le).trans hr'
  have hg (i : ι) : 0 < 1-2*s*normalizedUpperEigenvalue x i := by
    have h := mul_le_mul_of_nonneg_left (hc i) hs.le
    linarith only [h,hds]
  refine ⟨hg,?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    entropyRemainder_transfer ha has hd hds (comparison_eigenvalue_nonneg hx i) (hc i))
  change (∑ i,entropyRemainder s (normalizedUpperEigenvalue x i)) ≤
    ∑ i,r*entropyRemainder a (normalizedUpperEigenvalue x i) at hsum
  rw [← Finset.mul_sum] at hsum
  rw [spectralLogCost_remainder h2] at hJ ⊢
  have hJ' : (∑ i,entropyRemainder a (normalizedUpperEigenvalue x i))/2 ≤
      J+a*normalizedUpperMean x := by linarith only [hJ]
  have hcoef : 0 ≤ r*a-s := sub_nonneg.mpr ((div_le_iff₀ ha).mp hr')
  have hmid := mul_le_mul_of_nonneg_left hJ' hr
  have hm' := mul_le_mul_of_nonneg_left hm hcoef
  have hR' := mul_le_mul_of_nonneg_right hR hJm
  nlinarith only [hsum,hmid,hm',hR']

lemma spectralLogCost_high {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i,x i^2=1)
    {s d k U : ℝ} (hs : 0 < s) (hd : 0 < d) (hds : 2*s*d < 1) {top : ι}
    (hk : 0 ≤ k) (hkx : k ≤ x top)
    (hc : ∀ i, normalizedUpperEigenvalue x i ≤ d)
    (hU : entropyRemainder s d/(2*d^2) ≤ U) :
    (∀ i, 0 < 1-2*s*normalizedUpperEigenvalue x i) ∧
      spectralLogCost s x ≤ -s*k^3+(1-k^4)*U := by
  have hg (i : ι) : 0 < 1-2*s*normalizedUpperEigenvalue x i := by
    have h := mul_le_mul_of_nonneg_left (hc i) hs.le
    linarith only [h,hds]
  refine ⟨hg,?_⟩
  have hk1 : k ≤ 1 := hkx.trans (normalized_upper_coordinate_le_one hx h2 top)
  have hv := normalized_comparison_square h2
  have heta : k^4 ≤ ∑ i,x i^4 :=
    (pow_le_pow_left₀ hk hkx 4).trans
      (Finset.single_le_sum (fun i _ => pow_nonneg (hx i) 4) (Finset.mem_univ top))
  have hmean : k^3 ≤ normalizedUpperMean x :=
    (pow_le_pow_left₀ hk hkx 3).trans
      (Finset.single_le_sum (fun i _ => pow_nonneg (hx i) 3) (Finset.mem_univ top))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    logRemainder_quadratic (show 0 ≤ 2*s by positivity) hd
      (comparison_eigenvalue_nonneg hx i) (hc i) hds)
  have he (i : ι) :
      ((normalizedUpperEigenvalue x i)^2/d^2)*
        (-Real.log (1-2*s*d)-2*s*d) =
      (entropyRemainder s d/d^2)*(normalizedUpperEigenvalue x i)^2 := by
    unfold entropyRemainder
    ring
  simp_rw [he] at hsum
  rw [← Finset.mul_sum] at hsum
  have hC : 0 ≤ entropyRemainder s d/d^2 :=
    div_nonneg (entropyRemainder_nonneg (sub_pos.mpr hds)) (sq_nonneg d)
  have h1 := mul_le_mul_of_nonneg_left (show ∑ i,(normalizedUpperEigenvalue x i)^2 ≤ 1-k^4
    by linarith only [hv,heta]) hC
  have h2' := mul_le_mul_of_nonneg_left hU
    (sub_nonneg.mpr ((pow_le_pow_left₀ hk hk1 4).trans_eq (one_pow 4)))
  rw [spectralLogCost_remainder h2]
  have hα : entropyRemainder s d/d^2 = 2*(entropyRemainder s d/(2*d^2)) := by ring
  rw [hα] at hsum h1
  change (∑ i,entropyRemainder s (normalizedUpperEigenvalue x i)) ≤ _ at hsum
  nlinarith only [hsum,h1,h2',mul_le_mul_of_nonneg_left hmean hs.le]

def simpleCap (z : ℝ) : ℝ := z+z^2-2*z^3

lemma high_operator_cap {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i,x i^2=1)
    {top : ι} {k r d : ℝ} (hk : 0 ≤ k) (hkx : k ≤ x top) (hr : 0 ≤ r)
    (hr2 : 1-k^2 ≤ r^2) (hkCrit : 1+2*k-6*k^2 ≤ 0) (hk0 : 1/6 ≤ k)
    (hrCrit : 6*r^2 ≤ 1) (hkCap : simpleCap k ≤ d) (hrCap : simpleCap r ≤ d) :
    ∀ i, normalizedUpperEigenvalue x i ≤ d := by
  have hder (z : ℝ) : HasDerivAt simpleCap (1+2*z-6*z^2) z := by
    unfold simpleCap
    convert! ((hasDerivAt_id z).add ((hasDerivAt_id z).pow 2)).sub
      (((hasDerivAt_id z).pow 3).const_mul 2) using 1
    all_goals simp
    all_goals ring
  have hA : AntitoneOn simpleCap (Ici k) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    · exact (show Continuous simpleCap by unfold simpleCap; fun_prop).continuousOn
    · intro y _
      exact (hder y).hasDerivWithinAt
    · intro y hy
      have hy' : k ≤ y := interior_subset hy
      have h := mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ 6*(y+k)-2 by linarith)
      nlinarith only [h,hkCrit]
  have hM : MonotoneOn simpleCap (Icc 0 r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · exact (show Continuous simpleCap by unfold simpleCap; fun_prop).continuousOn
    · intro y _
      exact (hder y).hasDerivWithinAt
    · intro y hy
      have hh : y ∈ Icc 0 r := interior_subset hy
      nlinarith only [hh.1,hrCrit,pow_le_pow_left₀ hh.1 hh.2 2]
  intro i
  have hval : normalizedUpperEigenvalue x i ≤ simpleCap (x i) := by
    unfold normalizedUpperEigenvalue simpleCap
    nlinarith only [mul_le_mul_of_nonneg_right (normalized_upper_mean_bounds hx h2).2 (sq_nonneg (x i))]
  refine hval.trans ?_
  by_cases hi : i=top
  · subst i
    exact (hA (show k ∈ Ici k from (le_refl k : k ≤ k)) hkx hkx).trans hkCap
  · have hir := spectralTail_coord hx h2 hi hk hkx hr hr2
    exact (hM ⟨hx i,hir⟩ ⟨hr,le_rfl⟩ hir).trans hrCap

end
end SingularValueBounds.KL.GeneralUpper
