import SingularValueBounds.GeneralUpper.MomCurveData

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1200000

private def complementCube (a : ℝ) : ℝ := a^3+Real.sqrt (1-a^2)^3

private lemma complementCube_monotone {a b : ℝ} (ha : 0 ≤ a) (ha2 : 1/2 ≤ a^2)
    (hab : a ≤ b) (hb : b ≤ 1) : complementCube a ≤ complementCube b := by
  have hb0 := ha.trans hab
  have ha1 := hab.trans hb
  let c := Real.sqrt (1-a^2)
  let d := Real.sqrt (1-b^2)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hc2 : c^2=1-a^2 := Real.sq_sqrt (by nlinarith [ha,ha1])
  have hd2 : d^2=1-b^2 := Real.sq_sqrt (by nlinarith [hb0,hb])
  let u := a*c
  let v := b*d
  have hu : 0 ≤ u := mul_nonneg ha hc
  have hv : 0 ≤ v := mul_nonneg hb0 hd
  have hu1 : u ≤ 1/2 := by unfold u; nlinarith only [hc2,sq_nonneg (a-c)]
  have hv1 : v ≤ 1/2 := by unfold v; nlinarith only [hd2,sq_nonneg (b-d)]
  have huv : v ≤ u := by
    apply (sq_le_sq₀ hv hu).mp
    unfold u v
    rw [mul_pow,mul_pow,hc2,hd2]
    have hs := pow_le_pow_left₀ ha hab 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ b^2+a^2-1 by linarith)]
  have hpol : 1-3*u^2+2*u^3 ≤ 1-3*v^2+2*v^3 := by
    have h := mul_le_mul_of_nonneg_left (show u+v ≤ 1 by linarith) hu
    have h' := mul_le_mul_of_nonneg_left (show v ≤ 1 by linarith) hv
    have hdif : 0 ≤ 3*(u+v)-2*(u^2+u*v+v^2) := by nlinarith only [h,h',hu,hv]
    nlinarith only [mul_nonneg (sub_nonneg.mpr huv) hdif]
  have hcs : (a^3+c^3)^2 = 1-3*u^2+2*u^3 := by
    unfold u
    ring_nf
    have h : a^2+c^2 = 1 := by linarith [hc2]
    linear_combination ((a^2+c^2)^2+(a^2+c^2)+1-3*a^2*c^2)*h
  have hds : (b^3+d^3)^2 = 1-3*v^2+2*v^3 := by
    unfold v
    ring_nf
    have h : b^2+d^2=1 := by linarith [hd2]
    linear_combination ((b^2+d^2)^2+(b^2+d^2)+1-3*b^2*d^2)*h
  unfold complementCube
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [show (a^3+Real.sqrt (1-a^2)^3)^2=(a^3+c^3)^2 from rfl,
    show (b^3+Real.sqrt (1-b^2)^3)^2=(b^3+d^3)^2 from rfl,hcs,hds]
  exact hpol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
lemma spectral_mean_cap_large {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i,x i^2=1)
    {top : ι} {l m : ℝ} (hTop : 1/2 ≤ (x top)^2) (hl : x top ≤ l) (hl1 : l ≤ 1)
    (hm : l^3 ≤ m) (hm2 : (1-l^2)^3 ≤ (m-l^3)^2) :
    normalizedUpperMean x ≤ m := by
  refine (normalized_upper_mean_le_complement hx h2 top).trans ?_
  refine (complementCube_monotone (hx top) hTop hl hl1).trans ?_
  have hl0 := (hx top).trans hl
  have hdr : 0 ≤ 1-l^2 := by nlinarith
  have h := Real.sq_sqrt hdr
  have hs : (Real.sqrt (1-l^2)^3)^2 = (1-l^2)^3 := by rw [← pow_mul, mul_comm 3, pow_mul, h]
  have hfinal : Real.sqrt (1-l^2)^3 ≤ m-l^3 :=
    (sq_le_sq₀ (by positivity) (sub_nonneg.mpr hm)).mp (hs.trans_le hm2)
  unfold complementCube
  linarith only [hfinal]

def AffineMomRow.checkCoverage (r : AffineMomRow) : Bool :=
  (0:Fr).le r.lo && r.hi.le 1 &&
  ((r.hi.le r.radius) || ((0:Fr).le r.radius && (1-r.lo^2).le (r.radius^2))) &&
  ((r.hi.le r.meanCap) ||
   ((⟨1,2⟩:Fr).le (r.lo^2) && (r.hi^3).le r.meanCap &&
     ((1-r.hi^2)^3).le ((r.meanCap-r.hi^3)^2)))

lemma AffineMomRow.coverage_sound {r : AffineMomRow} (hc : r.checkCoverage = true)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i,x i^2=1) {top : ι}
    (hTop : spectralTop x=x top) (hκ : spectralTop x ∈ Icc r.lo.val r.hi.val) :
    (∀ i, i≠top → x i≤r.radius.val) ∧ normalizedUpperMean x≤r.meanCap.val := by
  simp only [AffineMomRow.checkCoverage,Bool.and_eq_true,Bool.or_eq_true,Fr.le_iff,
    Fr.val_zero,Fr.val_one,Fr.val_sub,Fr.val_pow] at hc
  obtain ⟨⟨⟨hk,hl⟩,hr⟩,hm⟩ := hc
  rw [hTop] at hκ
  constructor
  · intro i hi
    rcases hr with hr | ⟨h0,h1⟩
    · exact (spectralTop_coord i).trans (by rw [hTop]; exact hκ.2.trans hr)
    · exact spectralTail_coord hx h2 hi hk hκ.1 h0 h1
  · rcases hm with hm | ⟨⟨hhalf,hu⟩,hu2⟩
    · have hbound (i : ι) : x i≤r.meanCap.val :=
        (spectralTop_coord i).trans (by rw [hTop]; exact hκ.2.trans hm)
      unfold normalizedUpperMean
      calc
        (∑ i,x i^3) ≤ ∑ i,r.meanCap.val*x i^2 := by
          apply Finset.sum_le_sum
          intro i _
          nlinarith only [mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg (x i))]
        _ = _ := by rw [← Finset.mul_sum,h2,mul_one]
    · have hh : 1/2 ≤ (x top)^2 := by
        have h' := pow_le_pow_left₀ hk hκ.1 2
        norm_num at hhalf
        exact hhalf.trans h'
      exact spectral_mean_cap_large hx h2 hh hκ.2 hl hu hu2

end
end SingularValueBounds.KL.GeneralUpper
