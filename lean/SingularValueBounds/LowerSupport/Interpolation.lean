import SingularValueBounds.LowerSupport.Check
import SingularValueBounds.GeneralUpper.MeanConvex

/-!
# Interpolation between cubic-mean endpoints

Log-convexity of the two inverse-square terms is the only extra
ingredient needed for the weighted test.
-/
namespace SingularValueBounds.LowerSupport
open Real Set KL KL.GeneralUpper

private lemma positive_mix {u v a b : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) (ha : 0 < a) (hb : 0 < b) :
    0 < u*a+v*b := by
  rcases hu.eq_or_lt with h|h
  · have : 0 < v := by linarith
    positivity
  · positivity

private lemma chord_pair {u v a b c d : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    1/((u*a+v*b)^2*(u*c+v*d)^2) ≤ u*(1/(a^2*c^2))+v*(1/(b^2*d^2)) := by
  have h₁ := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr ha) (mem_Ioi.mpr hb) hu hv hs
  have h₂ := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hc) (mem_Ioi.mpr hd) hu hv hs
  have h₃ := convexOn_exp.2 (mem_univ (-2*(log a+log c))) (mem_univ (-2*(log b+log d))) hu hv hs
  simp only [smul_eq_mul] at h₁ h₂ h₃
  have he (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      exp (-2*(log x+log y)) = 1/(x^2*y^2) := by
    rw [neg_mul,exp_neg,← log_mul hx.ne' hy.ne',
      show 2*log (x*y) = log ((x*y)^2) by rw [log_pow]; norm_num,
      Real.exp_log (by positivity),mul_pow,one_div]
  rw [he _ _ ha hc,he _ _ hb hd] at h₃
  rw [← he _ _ (positive_mix hu hv hs ha hb) (positive_mix hu hv hs hc hd)]
  exact (Real.exp_le_exp.mpr (by linarith only [h₁,h₂])).trans h₃

private lemma chord_prior {u v a b c d r : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < 1-c) (hd : 0 < 1-d) :
    P r (u*a+v*b) (u*c+v*d) ≤ u*P r a c + v*P r b d := by
  have h1 := chord_inv hu hv hs hc hd
  have h2 := chord_pair hu hv hs ha hb hc hd
  have h3 := chord_pair hu hv hs zero_lt_one zero_lt_one hc hd
  have hmix : u*(1-c)+v*(1-d)=1-(u*c+v*d) := by linarith
  rw [hmix] at h1 h2 h3
  simp only [mul_one,hs,one_pow,one_mul] at h3
  have hh := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1/(2*r) by positivity)
  have hj := mul_le_mul_of_nonneg_left (add_le_add h3
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)))
    (show 0 ≤ 1/(4*(1.4*r)*r) by positivity)
  have he := congrArg (fun z : ℝ => z*(log r - 1 + (1/r)*(1.4*r/4))) hs
  unfold P
  simp only [div_eq_mul_inv,mul_inv_rev] at hh hj he ⊢
  linarith only [hh,hj,he]

set_option maxHeartbeats 1200000 in
lemma contribution_chord {r : Support} {u v m a b x H K f g : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) (hm : u*a+v*b=m)
    (ha : Pointwise r a x H f) (hb : Pointwise r b x K g) :
    let θ := (dec r.θ).val
    let ν := (dec r.ν).val
    0 < 1-coef θ ν m x ∧ (r.d ≠ 0 → 0 < E θ ν m x) ∧
    contribution r m x ≤ u * contribution r a x + v * contribution r b x := by
  intro θ ν
  let c := coef θ ν a x
  let d := coef θ ν b x
  have hc : 0 < 1-c := ha.1
  have hd : 0 < 1-d := hb.1
  have he : u*E θ ν a x+v*E θ ν b x=E θ ν m x := by
    unfold E
    linear_combination (2*θ*(1+x*(ν-2*x)))*hs + (2*θ*x)*hm
  have hcd : u*c+v*d=coef θ ν m x := by
    unfold c d coef
    linear_combination x*he
  have hgap : u*(1-c)+v*(1-d)=1-coef θ ν m x := by linarith
  refine ⟨hgap ▸ positive_mix hu hv hs hc hd, fun hn =>
    he ▸ positive_mix hu hv hs (ha.2.1 hn) (hb.2.1 hn), ?_⟩
  have ht := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hc) (mem_Ioi.mpr hd) hu hv hs
  simp only [smul_eq_mul, hgap] at ht
  have ht' : -log (1-coef θ ν m x)/2-θ*x ≤
      u*(-log (1-c)/2-θ*x)+v*(-log (1-d)/2-θ*x) := by
    linarith only [ht, congrArg (fun z => z*θ*x) hs]
  unfold contribution
  by_cases h0 : r.d=0
  · simp only [h0,if_true,add_zero]
    exact ht'
  have hp := chord_prior hu hv hs (show 0 < (dec r.d).val by
    rw [dec_val]; have := Nat.pos_of_ne_zero h0; positivity)
    (ha.2.1 h0) (hb.2.1 h0) hc hd
  rw [he,hcd] at hp
  simp only [if_neg h0]
  unfold c d θ ν at hp ht'
  linarith only [ht', mul_le_mul_of_nonneg_left hp (sq_nonneg x)]

end SingularValueBounds.LowerSupport
