import SingularValueBounds.UnitLower.Rows
import SingularValueBounds.UnitLower.Rate
import SingularValueBounds.UnitLower.Ranges
import SingularValueBounds.UnitLower.Budget
import SingularValueBounds.Lower.Average

/-! # The analytic ranges of the lower tail at unit proxy -/

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} [NeZero n] (X : Fin m → Ω → Fin n → ℝ)
  (hi : iIndepFun X μ) (hiso : ∀ i, CentredIsotropic μ (X i))
  (hsg : ∀ i, SubGaussianMGF μ (X i) 1)

private lemma scale {D T : ℝ} (hD : 0 < D) (hT : D < T) :
    let ε := D/(T-D)
    ε/(1+ε) = D/T ∧ (1+ε)*((T-D)^2 + D^2/ε) = T^2 := by
  have hd := sub_pos.mpr hT
  have ht := hD.trans hT
  dsimp only
  constructor <;> field_simp <;> ring

include hi hiso hsg

omit hsg in
set_option maxHeartbeats 800000 in
private lemma tail_of_rate {D T ℓ F : ℝ} (hD : 0 < D) (hT : D < T) (hℓ : 0 < ℓ)
    (k : LowerProfile (√(Fintype.card (Fin n)))) (hbudget : k.budget 1 n ≤ D^2)
    (hrow : ∀ (i : Fin m) (R : PositiveResolvent (Fin n)),
      let ε := D/(T-D)
      R.val.trace + KL.frobenius R.val*k.height (traceRatio R) ≤ ε →
      Integrable (fun ω => exp (-ℓ*(1+ε)*lowerShift R.val R.2 (X i ω))) μ ∧
      (∫ ω, exp (-ℓ*(1+ε)*lowerShift R.val R.2 (X i ω)) ∂μ) ≤ exp F) :
    μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤ T-D} ≤ exp (ℓ*T^2 + m*F) := by
  let ε := D/(T-D)
  have hε : 0 < ε := div_pos hD (sub_pos.mpr hT)
  let u := 1*(n:ℝ)/ε
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hu : 0 < u := by unfold u; positivity
  have ht := k.probability X (fun i => (hiso i).measurable) hi
    (x := T-D) zero_lt_one hε hu rfl hℓ (fun _ => F) (by
      intro i ω c R
      apply hrow i R
      have hh := (k.barrier zero_le_one hε).cap
        (rowProcess c false (scalarResolvent u hu) X i.val ω).1
      change k.cost 1 R ≤ ε at hh
      rwa [k.cost_eq, one_mul] at hh)
  simp only [sum_const, card_range, nsmul_eq_mul] at ht
  have hs := (scale hD hT).2
  apply ht.trans
  rw [exp_le_exp]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hℓ.le) le_rfl
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right hbudget hε.le)) (by positivity : 0 ≤ 1+ε)).trans_eq hs

private lemma tail_rational {D T z : ℝ} (hD : 0 < D) (hT : D < T) (hM : T < √m)
    (hz : 0 ≤ z) (hle : z ≤ √m-T+0.087*min (√m-T) T)
    (k : LowerProfile (√(Fintype.card (Fin n)))) (hbudget : k.budget 1 n ≤ D^2)
    (hk : ∀ s ∈ Set.Icc (1:ℝ) (√n), envelope (D/T) s ≤ k.height s) :
    μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤ T-D} ≤ exp (-0.3986*z^2) := by
  let l := (√m-T)/(2*T)
  have ht := hD.trans hT
  have hl : 0 < l := div_pos (sub_pos.mpr hM) (by positivity)
  refine (tail_of_rate X hi hiso (F := rowRate l) hD hT hl k hbudget ?_).trans ?_
  · intro i R ε hcap
    have hs := traceRatio_mem R
    rw [Fintype.card_fin] at hs
    have he := hk _ hs
    rw [← (scale hD hT).1] at he
    obtain ⟨hi',hb⟩ := row_rational R (hsg i) (hiso i)
      (div_pos hD (sub_pos.mpr hT)) hl hcap he
    exact ⟨hi', hb.trans (rate_of_rational hl)⟩
  · rw [exp_le_exp]
    have he := rate_comparison (ht.trans hM) ht hM hz hle
    rw [sq_sqrt (by positivity : 0 ≤ (m : ℝ))] at he
    exact he

private lemma tail_moderate {N T z : ℝ} (hN : 20/9 ≤ N)
    (hT : N+0.81 < T) (hM : √m-T = z-0.39)
    (hz : 1.25 ≤ z) (hz' : z ≤ 4.9) (he : N = √n) :
    μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤ T-(N+0.81)} ≤ exp (-0.3986*z^2) := by
  obtain ⟨l,v,hl,hv,hv',hcmp,hslack⟩ := moderate_parameters hN hT.le hz hz'
  have hD : 0 < N+0.81 := by linarith
  have ht : 3 ≤ T := by linarith
  have ht₀ := hD.trans hT
  have hℓ : 0 < l/T := by positivity
  have he' : √(Fintype.card (Fin n)) = N := by rw [Fintype.card_fin, he]
  have hn : N^2 = n := by rw [he, sq_sqrt (by positivity)]
  let k := standard (√(Fintype.card (Fin n)))
  have hb : k.budget 1 n ≤ (N+0.81)^2 := by
    unfold k
    rw [he']
    exact (standard_budget (by linarith) hn).1
  let F := -(l/T)/(1+v*(l/T)+(l/T)^2/4)
  refine (tail_of_rate X hi hiso (F := F) hD hT hℓ k hb ?_).trans ?_
  · intro i R ε hcap
    have hs := traceRatio_mem R
    rw [he'] at hs
    have hθ : ε/(1+ε) = (N+0.81)/T := (scale hD hT).1
    have hk : envelope (ε/(1+ε)) (traceRatio R) ≤ k.height (traceRatio R) := by
      rw [hθ]
      exact standard_dominates (N := √(Fintype.card (Fin n))) ((div_le_one ht₀).mpr hT.le) hs.1
    have h₁ : (1:ℕ) ≤ 1 := le_rfl
    have hε := div_pos hD (sub_pos.mpr hT)
    obtain ⟨_,hint,hb'⟩ := row_exp R (hsg i) (hiso i) hε hℓ hcap hk h₁
      (multiplicity_one _) hv hv' (r := 0) le_rfl (by norm_num) (by
        intro q hq
        change _ ≤ ε/(1+ε)*(_-mixedEnvelope (ε/(1+ε)) _ _)
        rw [hθ]
        exact hslack _ hs q hq)
    simp only [Nat.cast_one, div_one, max_eq_left (sub_nonpos.mpr hv'),
      mul_zero, zero_div, sub_zero] at hb'
    exact ⟨hint, hb'⟩
  · have hrate := moderate_rate ht hM hl hv hcmp
    rw [sq_sqrt (by positivity : 0 ≤ (m:ℝ))] at hrate
    exact Real.exp_le_exp.mpr hrate

/-- All cases outside the bounded comparison of the two remaining parameters. -/
theorem analytic_lower {z : ℝ} (hz : 0 < z) (hgap : √n+0.42 < √m-z)
    (h : n ≤ 4 ∨ 600 ≤ √n ∨ 1.25 ≤ z ∨ (√n+0.42)/(√m-z) ≤ 0.063) :
    μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤ √m-√n-0.42-z} ≤
      exp (-0.3986*z^2) := by
  let N := √(n:ℝ)
  let M := √(m:ℝ)
  have hn : N^2 = n := sq_sqrt (by positivity)
  have hN : 1 ≤ N := Real.one_le_sqrt.mpr (by exact_mod_cast (NeZero.pos n))
  have hd : 0 < N+0.42 := by linarith
  have he : √(Fintype.card (Fin n)) = N := by rw [Fintype.card_fin]
  change N+0.42 < M-z at hgap
  change μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤ M-N-0.42-z} ≤ _
  by_cases hs : n ≤ 4 ∨ 600 ≤ N ∨ (N+0.42)/(M-z) ≤ 0.063
  · have ht := hd.trans hgap
    have hsmall := small_budget hN hn ((div_le_one ht).mpr hgap.le) hs
    obtain ⟨k,hk,hk'⟩ : ∃ k : LowerProfile (√(Fintype.card (Fin n))),
        k.budget 1 n ≤ (N+0.42)^2 ∧ ∀ s ∈ Set.Icc (1:ℝ) (√n),
          envelope ((N+0.42)/(M-z)) s ≤ k.height s := by rw [he]; exact hsmall
    rw [show M-N-0.42-z = M-z-(N+0.42) by ring]
    apply tail_rational X hi hiso hsg hd hgap (sub_lt_self _ hz) hz.le _ k hk hk'
    change z ≤ M-(M-z)+0.087*min (M-(M-z)) (M-z)
    rw [sub_sub_cancel]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_min hz.le ht.le))
  have hn₅ : 5 ≤ n := by omega
  have hN' : 20/9 ≤ N := le_of_sq_le_sq (by
    rw [hn]
    linarith only [show 5 ≤ (n:ℝ) by exact_mod_cast hn₅]) (by linarith)
  have hz₀ : 1.25 ≤ z := by
    change n ≤ 4 ∨ 600 ≤ N ∨ 1.25 ≤ z ∨ (N+0.42)/(M-z) ≤ 0.063 at h
    tauto
  rcases le_total z 4.9 with hz₁ | hz₁
  · rw [show M-N-0.42-z = M-z+0.39-(N+0.81) by ring]
    exact tail_moderate X hi hiso hsg hN' (by linarith)
      (show M-(M-z+0.39) = z-0.39 by ring) hz₀ hz₁ rfl
  let D := min (N+0.81) ((N+0.42)/0.93)
  let T := M-N-0.42-z+D
  have hD : 0 < D := lt_min (by linarith) (by positivity)
  have hT : D < T := by unfold T; linarith
  have hd₁ : D ≤ N+0.81 := min_le_left _ _
  have hd₂ : D ≤ (N+0.42)/0.93 := min_le_right _ _
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<0.93)] at hd₂
  have hM : T < M := by unfold T; linarith
  have hle : z ≤ M-T+0.087*min (M-T) T := by
    rcases le_total (M-T) T with hh | hh
    · rw [min_eq_left hh]; unfold T; linarith
    · rw [min_eq_right hh]; unfold T; linarith
  rw [show M-N-0.42-z = T-D by unfold T; ring]
  apply tail_rational X hi hiso hsg hD hT hM hz.le hle
    (standard (√(Fintype.card (Fin n))))
  · rw [he]
    unfold D
    rcases le_total (N+0.81) ((N+0.42)/0.93) with hle | hle
    · rw [min_eq_left hle]; exact (standard_budget hN hn).1
    · rw [min_eq_right hle]; exact (standard_budget hN hn).2
  · intro s hs'
    exact standard_dominates ((div_le_one (hD.trans hT)).mpr hT.le) hs'.1

end SubGaussian.UnitLower
