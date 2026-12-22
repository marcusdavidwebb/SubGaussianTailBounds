import SingularValueBounds.GeneralUpper.MomShape
import SingularValueBounds.GeneralUpper.CurveEvidence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1000000

def comparisonGap (s m x : ℝ) : ℝ := 1-2*s*(x+m*x^2-2*x^3)

def coordBound (s m x T : ℝ) : Prop :=
  0 < comparisonGap s m x ∧ -Real.log (comparisonGap s m x)/(2*s) ≤ T

/-- Curve coefficients for the spectral moment test. -/
def spectralCurve (s m a c d rho : ℝ) : Curve ℝ :=
  ⟨2*s*a,2*s,2*s*c,-2*s*d,-2*s*rho,2*s,2*s*m,-4*s,1,0,0,0,false⟩

lemma coordBound_of_curve {s m a c d rho x : ℝ} (hs : 0 < s)
    (h : (spectralCurve s m a c d rho).ValidAt x) :
    coordBound s m x (a+x+c*x^2-d*x^3-rho*x^4) := by
  have hD : (spectralCurve s m a c d rho).D x = comparisonGap s m x := by
    unfold spectralCurve Curve.D Curve.E comparisonGap
    ring
  have hT : (spectralCurve s m a c d rho).T x = 2*s*(a+x+c*x^2-d*x^3-rho*x^4) := by
    unfold spectralCurve Curve.T
    ring
  have hd := h.1
  have ht := h.2.2.2
  rw [hD] at hd
  unfold Curve.score at ht
  rw [hD,hT] at ht
  simp only [spectralCurve, one_mul, zero_mul, zero_div, sub_zero, add_zero] at ht
  refine ⟨hd,(div_le_iff₀ (by positivity : 0 < 2*s)).mpr ?_⟩
  linarith only [ht]

lemma coordBound_interpolate {s a b m x A B : ℝ} (hs : 0 < s)
    (ha : a ≤ m) (hb : m ≤ b) (hab : a < b)
    (hA : coordBound s a x A) (hB : coordBound s b x B) :
    coordBound s m x ((b-m)/(b-a)*A+(m-a)/(b-a)*B) := by
  let u := (b-m)/(b-a)
  let v := (m-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr hab
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hb) hd.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ha) hd.le
  have hsuv : u+v=1 := by dsimp [u,v]; field_simp; ring
  have hm : u*a+v*b=m := by dsimp [u,v]; field_simp; ring
  have he : u*comparisonGap s a x+v*comparisonGap s b x=comparisonGap s m x := by
    unfold comparisonGap
    linear_combination (1-2*s*(x-2*x^3))*hsuv - (2*s*x^2)*hm
  have hpos : 0 < comparisonGap s m x := by
    have hp : 0 < min (comparisonGap s a x) (comparisonGap s b x) := lt_min hA.1 hB.1
    have h := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (comparisonGap s a x) (comparisonGap s b x)) hu)
      (mul_le_mul_of_nonneg_left (min_le_right (comparisonGap s a x) (comparisonGap s b x)) hv)
    rw [← add_mul, hsuv, one_mul, he] at h
    exact hp.trans_le h
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (show comparisonGap s a x ∈ Ioi 0 from hA.1)
    (show comparisonGap s b x ∈ Ioi 0 from hB.1) hu hv hsuv
  change u*Real.log (comparisonGap s a x)+v*Real.log (comparisonGap s b x) ≤
    Real.log (u*comparisonGap s a x+v*comparisonGap s b x) at hl
  rw [he] at hl
  refine ⟨hpos,(div_le_iff₀ (by positivity : 0 < 2*s)).mpr ?_⟩
  have hleft := (div_le_iff₀ (by positivity : 0 < 2*s)).mp hA.2
  have hright := (div_le_iff₀ (by positivity : 0 < 2*s)).mp hB.2
  nlinarith only [hl, mul_le_mul_of_nonneg_left hleft hu, mul_le_mul_of_nonneg_left hright hv]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
/-- The test omits the largest coordinate from the common envelope and uses a
separate affine bound at that coordinate. -/
lemma spectralLogCost_affine {x : ι → ℝ} (h2 : ∑ i, x i^2=1) {s J slope rho a b A B : ℝ}
    (hs : 0 < s) (hab : a < b) (hm0 : a ≤ normalizedUpperMean x)
    (hm1 : normalizedUpperMean x ≤ b) (top : ι)
    (hleft : ∀ i, i ≠ top → coordBound s a (x i) (x i + A*x i^2-slope*x i^3-rho*x i^4))
    (hright : ∀ i, i ≠ top → coordBound s b (x i) (x i + B*x i^2-slope*x i^3-rho*x i^4))
    (htopLeft : coordBound s a (x top)
      (J-A+slope*a+x top+A*x top^2-slope*x top^3-rho*x top^4))
    (htopRight : coordBound s b (x top)
      (J-B+slope*b+x top+B*x top^2-slope*x top^3-rho*x top^4)) :
    (∀ i, 0 < 1-2*s*normalizedUpperEigenvalue x i) ∧
      spectralLogCost s x ≤ s*(J-rho*(∑ i, x i^4)) := by
  let m := normalizedUpperMean x
  let u := (b-m)/(b-a)
  let v := (m-a)/(b-a)
  let C := u*A+v*B
  have hd : 0 < b-a := sub_pos.mpr hab
  have hsum : u+v=1 := by unfold u v; field_simp; ring
  have hm : u*a+v*b=m := by unfold u v; field_simp; ring
  let T := fun i => (if i = top then J-C+slope*m else 0)+
    x i+C*x i^2-slope*x i^3-rho*x i^4
  have hbnd (i : ι) : coordBound s m (x i) (T i) := by
    by_cases hi : i = top
    · subst i
      have h := coordBound_interpolate hs hm0 hm1 hab htopLeft htopRight
      change coordBound s m (x top) (u*(J-A+slope*a+x top+A*x top^2-slope*x top^3-rho*x top^4)+
        v*(J-B+slope*b+x top+B*x top^2-slope*x top^3-rho*x top^4)) at h
      convert h using 1
      simp only [T, if_true, C]
      linear_combination (J+x top-slope*x top^3-rho*x top^4)*(-hsum) - slope*hm
    · have h := coordBound_interpolate hs hm0 hm1 hab (hleft i hi) (hright i hi)
      change coordBound s m (x i) (u*(x i+A*x i^2-slope*x i^3-rho*x i^4)+
        v*(x i+B*x i^2-slope*x i^3-rho*x i^4)) at h
      convert h using 1
      simp only [T, if_neg hi, zero_add, C]
      linear_combination (x i-slope*x i^3-rho*x i^4)*(-hsum)
  refine ⟨fun i => (hbnd i).1, ?_⟩
  have ht : ∑ i, T i = J+(∑ i,x i)-rho*(∑ i,x i^4) := by
    unfold T
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h2, mul_one]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change J-C+slope*m+(∑ i,x i)+C-slope*m-rho*(∑ i,x i^4) = _
    ring
  have hlog := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hbnd i).2)
  change (∑ i, -Real.log (1-2*s*normalizedUpperEigenvalue x i)/(2*s)) ≤ ∑ i,T i at hlog
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ht] at hlog
  have h := (div_le_iff₀ (by positivity : 0 < 2*s)).mp hlog
  unfold spectralLogCost
  linarith only [h]

end
end SingularValueBounds.KL.GeneralUpper
