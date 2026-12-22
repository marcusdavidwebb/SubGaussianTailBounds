import SingularValueBounds.UnitLower.SurvivalCells
import SingularValueBounds.UnitLower.Determinant

/-! # Connecting the certified ratio to the stopped determinant -/

namespace SubGaussian.UnitLower.Check

open MeasureTheory ProbabilityTheory Real

lemma ratio_edge {z N M : ℝ} (hN : 0 < N) (hz : 0 < z) (hgap : N+0.42 < M-z) :
    ratio (1/N) ((N+0.42)/(M-z)) z = N/M := by
  have hM : 0 < M := by linarith
  have ht : 0 < M-z := by linarith
  unfold ratio
  field_simp
  ring

private lemma laguerre_condition {N M z r : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hr : 0 < r)
    (he : let t := (1/N)*(0.42+z)
          1+r^2 ≤ r*(2*(1+t)-N/M*(2*t+t^2)+(1/N)^2*(r-N/M))) :
    (M-N-0.42-z)^2*(N/M/r) ≤ (1-N/M/r)*(M^2*(N/M/r)-(N^2-1)) := by
  dsimp only at he
  field_simp at he ⊢
  linarith only [he]

private lemma exp_of_survival {z b : ℝ} (hz : 0 < z) (hb : 0.6314*z ≤ b) :
    1-b^2 ≤ exp (-0.3986*z^2) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [pow_le_pow_left₀ (by positivity) hb 2, sq_nonneg z]

lemma apply_survival {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)
    {z : ℝ} (hz : 0 < z) (hgap : √n+0.42 < √m-z)
    (h : Survives (1/√n) ((√n+0.42)/(√m-z)) z) :
    μ.real {ω | NLAlib.singularValues (A ω) (n-1) ≤ √m-√n-0.42-z} ≤
      exp (-0.3986*z^2) := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN : 0 < √n := by positivity
  have hM : 0 < √m := by linarith
  unfold Survives at h
  rw [ratio_edge hN hz hgap] at h
  obtain ⟨r,hr,hr',hβ,hlag,hprob⟩ := h
  have hc : 0 < √n/√m/r := by positivity
  have hc' := (div_le_one hr).mpr hβ
  have hcrit := laguerre_condition hN hM hr hlag
  rw [sq_sqrt hn₀.le, sq_sqrt (by positivity : 0 ≤ (m:ℝ))] at hcrit
  have he : (m:ℝ)*(√n/√m/r)^2*r^2 = n := by
    rw [div_pow, div_pow, sq_sqrt hn₀.le, sq_sqrt (by positivity)]
    have hm : 0 < (m:ℝ) := by exact_mod_cast hn.trans hnm
    field_simp
  have hv := pow_pos hr 2
  have hv' : r^2 < 1 := pow_lt_one₀ hr.le hr' (by decide)
  have hsub : {ω | NLAlib.singularValues (A ω) (n-1) ≤ √m-√n-0.42-z} ⊆
      {ω | NLAlib.singularValues (A ω) (n-1)^2 ≤ (√m-√n-0.42-z)^2} :=
    fun ω hω => pow_le_pow_left₀ (NLAlib.singularValues_nonneg (A ω) _) hω 2
  refine (measureReal_mono hsub).trans ?_
  rcases hprob with h | ⟨h₁,h₂,h₃,h₄⟩
  · exact (determinant_lower hn hnm hi hiso hsg hc hc' hcrit he hv hv').trans
      (exp_of_survival hz h)
  · have hn' : 64 ≤ n := by
      rw [one_div, one_div, inv_le_inv₀ hN (by norm_num : (0 : ℝ) < 8)] at h₁
      have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) h₁ 2
      rw [sq_sqrt hn₀.le] at h'
      norm_num at h'
      exact_mod_cast h'
    rw [div_pow, sq_sqrt hn₀.le, one_pow, ← mul_div_assoc, mul_one,
      div_le_iff₀ hn₀, mul_comm] at h₃
    rw [div_pow, sq_sqrt hn₀.le, one_pow, ← mul_div_assoc, mul_one] at h₄
    exact (determinant_lower_refined hn hnm hi hiso hsg hc hc' hcrit he hv hv' hn' h₂ h₃).trans
      (exp_of_survival hz h₄)

end SubGaussian.UnitLower.Check
