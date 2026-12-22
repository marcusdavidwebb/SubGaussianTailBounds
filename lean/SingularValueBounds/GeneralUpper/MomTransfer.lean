import SingularValueBounds.GeneralUpper.MomBasic
import SingularValueBounds.GeneralUpper.MomentTest

open MeasureTheory
open scoped Matrix BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1300000

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : ι → ℝ} {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p g q : ℝ}

def comparisonQuadratic (x : ι → ℝ) (Y : Ω → ι → ℝ) (ω : Ω) : ℝ :=
  ∑ i, normalizedUpperEigenvalue x i*(Y ω i)^2

def spectralLogCost (s : ℝ) (x : ι → ℝ) : ℝ :=
  -(∑ i, Real.log (1-2*s*normalizedUpperEigenvalue x i))/2 - s*(∑ i, x i)

omit [DecidableEq ι] [Nonempty ι] in
lemma comparison_eigenvalue_nonneg (hx : ∀ i, 0 ≤ x i) (i : ι) :
    0 ≤ normalizedUpperEigenvalue x i := by
  have hmean : (x i)^3 ≤ normalizedUpperMean x :=
    Finset.single_le_sum (fun i _ => pow_nonneg (hx i) 3) (Finset.mem_univ i)
  have h := mul_le_mul_of_nonneg_right hmean (sq_nonneg (x i))
  unfold normalizedUpperEigenvalue
  nlinarith only [h, mul_nonneg (hx i) (sq_nonneg (1-(x i)^2))]

lemma exp_comparison (D : ShiftData μ x Y X L p g q) {s J : ℝ}
    (hs : 0 ≤ s) (hgap : ∀ i, 0 < 1-2*s*normalizedUpperEigenvalue x i)
    (hJ : spectralLogCost s x ≤ J) :
    Integrable (fun ω => Real.exp (s*(comparisonQuadratic x Y ω-(∑ i, x i)-g*L))) μ ∧
    (∫ ω, Real.exp (s*(comparisonQuadratic x Y ω-(∑ i, x i)-g*L)) ∂μ) ≤
      Real.exp (J-s*g*L) := by
  let z := fun i => 1-2*s*normalizedUpperEigenvalue x i
  let C := Real.exp (-(s*(∑ i, x i)) - s*g*L)
  let W := fun ω => Real.exp (s*comparisonQuadratic x Y ω)
  have hi := diagonal_quadratic_exponential_bound D.hsg D.hY
    (normalizedUpperEigenvalue x) (comparison_eigenvalue_nonneg (fun i => (D.hx i).le))
    s hs (by simpa only [one_pow,mul_one] using hgap)
  have hW : Integrable W μ := hi.1
  have heq (ω : Ω) : Real.exp (s*(comparisonQuadratic x Y ω-(∑ i, x i)-g*L)) = C*W ω := by
    unfold C W
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  refine ⟨hW.const_mul C, ?_⟩
  rw [integral_const_mul]
  have hprod : (∏ i, (Real.sqrt (z i))⁻¹) = Real.exp (-(∑ i, Real.log (z i))/2) := by
    nth_rewrite 1 [← Real.exp_log (Finset.prod_pos (fun i _ =>
      inv_pos.mpr (Real.sqrt_pos.mpr (hgap i))))]
    congr 1
    rw [Real.log_prod (fun i _ => (inv_pos.mpr (Real.sqrt_pos.mpr (hgap i))).ne')]
    simp_rw [Real.log_inv, Real.log_sqrt (hgap _).le]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
  have hWb : (∫ ω, W ω ∂μ) ≤ Real.exp (-(∑ i, Real.log (z i))/2) := by
    rw [← hprod]
    simpa only [one_pow, mul_one, z, W, comparisonQuadratic] using hi.2
  apply (mul_le_mul_of_nonneg_left hWb (Real.exp_nonneg _)).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -(∑ i, Real.log (z i))/2 - s*(∑ i, x i) ≤ J at hJ
  linarith only [hJ]

/-- Numerical input for one entropy test with a witnessed lower bound on its scale term. -/
theorem moment_of_test (D : ShiftData μ x Y X L p g q) {j v : ℕ}
    (hj : 0 < j) (hv : 0 < v) {s t z η d T J h : ℝ}
    (hs : 0 < s) (ht : 0 < t) (ht1 : t ≤ 1/2) (hz : 0 < z) (hz1 : z ≤ 1)
    (htz : 2*t*z < 1) (hxz : ∀ i, (x i)^2 ≤ z)
    (hη : (∑ i, (x i)^4) ≤ η)
    (hgap : ∀ i, 0 < 1-2*s*normalizedUpperEigenvalue x i)
    (hJ : spectralLogCost s x ≤ J)
    (hT : 0 < T) (hd : 0 < d)
    (hU : Integrable (fun ω => (unshiftedQuadratic x Y ω)^j) μ)
    (hUb : (∫ ω, (unshiftedQuadratic x Y ω)^j ∂μ) ≤ d^j*T)
    (hscale : ((j:ℝ)*(j+v)/v)*h^2 ≤ s*g*L*(1-d))
    (hnum : (j:ℝ)/v*(Real.log ((j+v).factorial:ℝ)+
        (t+η*(-Real.log (1-2*t*z)-2*t*z)/(2*z^2))-(j+v)*Real.log t) -
      ((j:ℝ)+v)/v*Real.log T + J-s*g*L -
        ((j:ℝ)*(j+v)/v)*(2*h-h^2/2) ≤ 0) :
    (∫ ω, X ω^j ∂μ) ≤ T := by
  let A := t+η*(-Real.log (1-2*t*z)-2*t*z)/(2*z^2)
  let r := t*(1+g*L/q)
  let N := (j:ℝ)*(j+v)/v
  let a := q/(g*L)
  let H := Real.exp A*((j+v).factorial:ℝ)/r^(j+v)
  let Z := fun ω => s*(comparisonQuadratic x Y ω-(∑ i, x i)-g*L)
  have hL : 0 < L := zero_lt_one.trans_le D.hL
  have hg := D.hg
  have hq := D.hq
  have ha : 0 < a := div_pos hq (mul_pos hg hL)
  have hr : 0 < r := by unfold r; positivity
  have hH : 0 < H := by unfold H; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have hv' : 0 < (v:ℝ) := Nat.cast_pos.mpr hv
  have ht' : ∀ u, 0 ≤ u → μ.real {ω | u < X ω} ≤ Real.exp A * Real.exp (-(r*u)) :=
    D.htail z η t hz hz1 hxz hη ht ht1 htz
  have hXi := exponential_tail_moment D.hX.aemeasurable D.hnn (Real.exp_nonneg _) hr ht' (j-1)
  rw [show j-1+1=j by omega] at hXi
  have hXv := exponential_tail_moment D.hX.aemeasurable D.hnn (Real.exp_nonneg _) hr ht' (j+v-1)
  rw [show j+v-1+1=j+v by omega] at hXv
  have hcomp (ω : Ω) : (s*q)*(X ω-unshiftedQuadratic x Y ω) ≤ X ω*Z ω := by
    have hh := mul_le_mul_of_nonneg_left (D.hcomp ω) hs.le
    simpa only [unshiftedQuadratic, Z, comparisonQuadratic, mul_left_comm, mul_assoc] using hh
  obtain ⟨hEi,hEb⟩ := exp_comparison D hs.le hgap hJ
  apply moment_test hj hv hT hH (Real.exp_pos _) (mul_pos hs hq) hd D.hnn
    (unshiftedQuadratic_nonneg x Y) hcomp hXi.1 hU hUb hXv.1 hXv.2 hEi hEb
  have hinv : g*L/q = 1/a := by unfold a; field_simp [hq.ne', hg.ne', hL.ne']
  have hrlog : Real.log r = Real.log t + Real.log (1+1/a) := by
    unfold r
    rw [hinv, Real.log_mul ht.ne' (ne_of_gt (by positivity))]
  have hHlog : Real.log H = Real.log ((j+v).factorial:ℝ)+A -
      (j+v)*Real.log t - (j+v)*Real.log (1+1/a) := by
    unfold H
    rw [Real.log_div (by positivity) (pow_ne_zero _ hr.ne'), Real.log_mul (Real.exp_pos _).ne'
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), Real.log_exp, Real.log_pow, hrlog, Nat.cast_add]
    ring
  have hsc := scale_test hN ha hscale
  rw [Real.log_exp, hHlog]
  have hscaleEq : s*g*L*(1-d)*a = (s*q)*(1-d) := by
    unfold a
    field_simp [hg.ne', hL.ne']
  rw [hscaleEq] at hsc
  change (j:ℝ)/v*(Real.log ((j+v).factorial:ℝ)+A-(j+v)*Real.log t) -
    ((j:ℝ)+v)/v*Real.log T+J-s*g*L-N*(2*h-h^2/2) ≤ 0 at hnum
  have he :
      J-s*g*L-Real.log T+(j:ℝ)/v*(Real.log ((j+v).factorial:ℝ)+A-
        (j+v)*Real.log t-(j+v)*Real.log (1+1/a)-Real.log T) =
      (j:ℝ)/v*(Real.log ((j+v).factorial:ℝ)+A-(j+v)*Real.log t)-
        ((j:ℝ)+v)/v*Real.log T+J-s*g*L-N*Real.log (1+1/a) := by
    unfold N
    field_simp [hv'.ne']
    ring
  rw [he]
  linarith only [hnum,hsc]

end
end SingularValueBounds.KL.GeneralUpper
