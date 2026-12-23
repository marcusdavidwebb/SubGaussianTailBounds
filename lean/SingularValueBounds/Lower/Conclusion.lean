import SingularValueBounds.Lower.Mass
import SingularValueBounds.Lower.Single
import SingularValueBounds.LowerEntropy.Bounds

/-!
# From the checked level inequalities to the general lower tail

The same line profile applies to every row and every positive resolvent.
Its integrated budget is non-strict; the transfer uses the strict slack in
the rounded slope. In one dimension the exact shift has zero excess.
-/

namespace SingularValueBounds.KL

open MeasureTheory ProbabilityTheory Real Lower.Levels

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} [NeZero n] {K L : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma control_of_normalized_cost (k : LowerProfile (√(Fintype.card (Fin n))))
    (X : Ω → Fin n → ℝ) (hK : 0 < K) (hL : 0 < L)
    (h : ∀ R : PositiveResolvent (Fin n),
      K^2*L*LowerEntropy.e μ X K L R.2 ≤ k.height (traceRatio R)) :
    k.controls μ X K := by
  intro R
  have hF := frobenius_pos R.2
  rw [k.cost_eq]
  refine le_trans (le_of_eq ?_)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h R) hF.le))
  unfold LowerEntropy.e traceRatio
  field_simp
  ring

theorem lower_tail_general_of_levels (X : Fin m → Ω → Fin n → ℝ)
    (hnm : n ≤ m) (hK : 1 ≤ K) (hind : iIndepFun X μ)
    (hiso : ∀ i, CentredIsotropic μ (X i)) (hsg : ∀ i, SubGaussianMGF μ (X i) K)
    {t : ℝ} (ht : 0 ≤ t)
    (hlevels : 2 ≤ n →
      let L := logParameter K
      ∃ (base step top lo : ℕ) (tree : Tree),
        ruleCheck base step top lo tree = true ∧ (lo:ℝ)*L ≤ scale ∧
        ∀ (i : Fin m) (R : PositiveResolvent (Fin n)),
          let e := LowerEntropy.e μ (X i) K L R.2
          scale*e ≤ top ∧ ∀ l ∈ tree.lines,
            Controls l (coord L (traceRatio R)) (coord L (√n)) (scale*e)) :
    μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤
      √m - K*√n - 2.45*K*logParameter K - 1.58*K*√(logParameter K)*t} ≤
      exp (-t^2/2) := by
  by_cases hn : 2 ≤ n
  · let L := logParameter K
    let N := √(Fintype.card (Fin n))
    have he : N = √n := by unfold N; rw [Fintype.card_fin]
    have hns : N^2 = n := by rw [he, sq_sqrt (by positivity)]
    have hN : 1 ≤ N := by
      rw [he, one_le_sqrt]
      exact_mod_cast (NeZero.pos n)
    have hL : 0 < L := zero_lt_one.trans_le (one_le_logParameter hK)
    have hk := zero_lt_one.trans_le hK
    obtain ⟨base,step,top,lo,tree,hr,hu,hrow⟩ := hlevels hn
    let k := profile N K L hL base step tree.lines
    have hb : k.budget (K^2) n ≤ (K*N+2.45*K*L)^2 :=
      rule_budget hr hns hN hL hu
    have hc (i : Fin m) : k.controls μ (X i) K := by
      apply control_of_normalized_cost k (X i) hk hL
      intro R
      obtain ⟨h₁,h₂⟩ := hrow i R
      rw [← he] at h₂
      exact rule_bound hr hL h₁ h₂
    apply lower_tail_of_profiles hnm X hK hind hiso hsg _ ht
    intro d hd
    rw [← he] at hd
    exact ⟨k,hb.trans_lt (pow_lt_pow_left₀ hd (by positivity) (by decide)),hc⟩
  · have h₁ : n = 1 := by have := NeZero.pos n; omega
    subst n
    exact single_lower hnm X hK hind hiso hsg ht

end SingularValueBounds.KL
