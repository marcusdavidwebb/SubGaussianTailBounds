import SingularValueBounds.GeneralUpper.MeanHolder

/-! The analytic mean estimate, with finite spectral and parameter tests separated. -/
open MeasureTheory Real
namespace SingularValueBounds.KL.GeneralUpper
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : ι → ℝ} {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p g q : ℝ}

lemma unshifted_mean (D : ShiftData μ x Y X L p g q) :
    Integrable (unshiftedQuadratic x Y) μ ∧ (∫ ω, unshiftedQuadratic x Y ω ∂μ) = p := by
  have hi (i : ι) : Integrable (fun ω => (Y ω i)^2) μ := by
    simpa only [single_dotProduct, one_mul] using
      D.hsg.directional_integrable_pow (Pi.single i 1) 2
  have he (i : ι) : (∫ ω, (Y ω i)^2 ∂μ) = p := by
    simpa using D.hiso (Pi.single i 1) (by simp)
  unfold unshiftedQuadratic
  simp_rw [mul_pow]
  have hh := fun i => (hi i).const_mul ((x i)^2)
  refine ⟨integrable_finsetSum _ (fun i _ => hh i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hh i)]
  simp_rw [integral_const_mul, he]
  rw [← Finset.sum_mul,D.h2,one_mul]

omit [DecidableEq ι] [Nonempty ι] in
lemma plain_cost_eq (s : ℝ) (x : ι → ℝ) : J x s 0 = spectralLogCost s x := by
  simp only [J, spectralLogCost, A, tilt, normalizedUpperEigenvalue,
    mul_zero, zero_mul, add_zero, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib]

private lemma pass_cost {s ν H P : ℝ} (hp : p = exp (2-2*L))
    (hs : 0 < s) (hg : 0 < g) (hq : 0 < q) (hL : 0 < L) (hν : 0 ≤ ν)
    (ht : Success s g ν P H L) :
    s*q*(exp (H-s*g*L)/(1+(g*L+ν)/q)-p) ≤
      (exp (s*q)-1-s*q)*(p-exp (P-s*g*L)) := by
  let c := 1+(g*L+ν)/q
  let w := s*q
  have hc : 0 < c := by unfold c; positivity
  have hw : 0 < w := mul_pos hs hq
  have hsc (a : ℝ) : exp (a-s*g*L) = p*exp (a-charge s g L) := by
    rw [hp, ← exp_add, charge]
    congr 1
    ring
  have h := ht.2 w hw
  rw [show w+s*(g*L+ν)=w*c by unfold w c; field_simp] at h
  have hh := mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ hw).mp
    (show w*exp (H-charge s g L) ≤ w*(c*(1+(1-exp (P-charge s g L))*psi w))
      by linarith only [h])) (show 0 ≤ p by rw [hp]; positivity)
  change w*(exp (H-s*g*L)/c-p) ≤ (exp w-1-w)*(p-exp (P-s*g*L))
  rw [hsc,hsc]
  unfold psi at hh
  field_simp at hh ⊢
  linarith only [hh]

set_option maxHeartbeats 1400000 in
theorem mean_reduction (D : ShiftData μ x Y X L p g q) {s ν H P B t F : ℝ} {u : ℕ}
    (hs : 0 < s) (hν : 0 ≤ ν) (hu : 2 ≤ u) (ht : 0 < t)
    (hpr : Prior μ x Y s P)
    (hg : ∀ i, A x (nextRate s u) 0 i < 1) (hj : J x (nextRate s u) 0 ≤ B)
    (hTail : ∀ y : ℝ, 0 ≤ y → μ.real {ω | y < X ω} ≤
      exp F * exp (-(t*(1+(g*L+ν)/q)*y)))
    (hH : ((u:ℝ)-1)*B + F + log (u.factorial:ℝ) - u*log t ≤ u*H)
    (htest : Success s g ν P H L) : (∫ ω, X ω ∂μ) ≤ p := by
  let U := unshiftedQuadratic x Y
  let Q := fun ω => comparisonQuadratic x Y ω-(∑ i,x i)-g*L
  let c := 1+(g*L+ν)/q
  let Z := fun ω => s*Q ω
  have hq := D.hq
  have hgp := D.hg
  have hL := zero_lt_one.trans_le D.hL
  have hc : 0 < c := by unfold c; positivity
  have hv : 0 < (u:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hu)
  have hQ : Measurable Q := by
    have hm := D.hY
    unfold Q comparisonQuadratic
    fun_prop
  have hcomp (ω) : s*q*(X ω-U ω) ≤ X ω*Z ω := by
    have h : q*(X ω-U ω) ≤ X ω*Q ω := D.hcomp ω
    unfold Z
    linarith only [mul_le_mul_of_nonneg_left h hs.le]
  have hi : Integrable X μ := by
    simpa using (exponential_tail_moment D.hX.aemeasurable D.hnn (exp_nonneg _) (mul_pos ht hc)
      hTail 0).1
  have hprior : Integrable (fun ω => U ω*exp (Z ω)) μ ∧
      (∫ ω, U ω*exp (Z ω) ∂μ) ≤ exp (P-s*g*L) := by
    let d := exp (-(s*(∑ i,x i))-s*g*L)
    have hid (ω) : U ω*exp (Z ω) =
        d*(U ω*exp (s*comparisonQuadratic x Y ω)) := by
      unfold Z Q d
      rw [mul_left_comm, ← exp_add]
      congr 2
      ring
    simp_rw [hid]
    refine ⟨hpr.1.const_mul d, ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hpr.2 (exp_nonneg _)).trans (le_of_eq ?_)
    rw [← exp_add]
    congr 1
    ring
  have hgap (i) : 0 < 1-2*nextRate s u*normalizedUpperEigenvalue x i := by
    simpa only [A,tilt,normalizedUpperEigenvalue,mul_zero,zero_mul,add_zero] using sub_pos.mpr (hg i)
  have hex := exp_comparison D (show 0 ≤ nextRate s u by unfold nextRate; positivity)
    hgap ((plain_cost_eq _ _).symm.le.trans hj)
  have hH' : ((u:ℝ)-1)*(B-nextRate s u*g*L)+F+log (u.factorial:ℝ)-u*log t ≤
      u*(H-s*g*L) := by
    have he : ((u:ℝ)-1)*nextRate s u = s*u := by unfold nextRate; field_simp
    linarith only [hH, congrArg (fun z => z*g*L) he]
  have hholder := holder_from_tail hu D.hX hQ D.hnn hc ht hTail hex.1 hex.2 hH'
  exact mean_test (mul_pos hs hq) (unshiftedQuadratic_nonneg x Y) hcomp hi
    (unshifted_mean D).1 (unshifted_mean D).2 hprior.1 hprior.2 hholder.1 hholder.2
    (pass_cost D.hp hs hgp hq hL hν htest)

end
end SingularValueBounds.KL.GeneralUpper
