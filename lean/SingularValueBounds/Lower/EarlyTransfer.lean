import SingularValueBounds.Lower.Average
import SingularValueBounds.Lower.EarlySum
import SingularValueBounds.UnitLower.Rows

/-! # The lower tail with the first-row gain at unit proxy -/
open SingularValueBounds SingularValueBounds.KL MeasureTheory ProbabilityTheory Real Finset
namespace SubGaussian.UnitLower
noncomputable section
set_option maxHeartbeats 1400000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} [NeZero n]

theorem early_tail (X : Fin m → Ω → Fin n → ℝ)
    (hi : iIndepFun X μ) (hiso : ∀ i, CentredIsotropic μ (X i))
    (hsg : ∀ i, SubGaussianMGF μ (X i) 1) (hnm : n ≤ m)
    (k : LowerProfile (√(Fintype.card (Fin n))))
    {ε ℓ L η v : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) (hL : L ∈ Set.Icc (0:ℝ) 1)
    (hη : 1/√n ≤ η) (hη1 : η ≤ 0.45) (hv : v ∈ Set.Icc (1:ℝ) 2)
    (hk : ∀ s ∈ Set.Icc 1 (√n),
      L ≤ k.height s ∧ envelope (ε/(1+ε)) s ≤ k.height s)
    (hslack : ∀ s ∈ Set.Icc 1 (√n), ∀ q ∈ Set.Icc (0:ℝ) 1,
      (q+1-v)*ℓ*(1+ℓ/2)^2*(s+k.height s) ≤
        ε/(1+ε)*(k.height s-mixedEnvelope (ε/(1+ε)) s q)) (x : ℝ) :
    let D := meanDenominator m n ε ℓ L η v
    0 < D ∧ μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤ x} ≤
      exp (ℓ*((1+ε)*(x^2+k.budget 1 n / ε))-m*ℓ/D) := by
  intro D
  have hn := NeZero.pos n
  have hm := hn.trans_le hnm
  let d i := rowDenominator n i ε ℓ L v
  let u := (1:ℝ)*n/ε
  have hu : 0 < u := by unfold u; positivity
  let C := k.barrier zero_le_one hε
  let R₀ := scalarResolvent (ι := Fin n) u hu
  have hrow (i : Fin m) (ω : Ω) :
      let R := C.rule.prepared (rowProcess C.rule false R₀ X i.val ω).1
      0 < d i.val ∧
      Integrable (fun ξ => exp (-ℓ*(1+ε)*lowerShift R.val R.2 (X i ξ))) μ ∧
      (∫ ξ, exp (-ℓ*(1+ε)*lowerShift R.val R.2 (X i ξ)) ∂μ) ≤ exp (-ℓ/d i.val) := by
    intro R
    have hmem : traceRatio R ∈ Set.Icc 1 (√n) := by simpa using traceRatio_mem R
    have hb : R.val.trace + KL.frobenius R.val*k.height (traceRatio R) ≤ ε := by
      have hcap : k.cost 1 R ≤ ε := C.cap _
      rwa [k.cost_eq, one_mul] at hcap
    have hj : 1 ≤ multiplicityAt n i.val := le_max_left _ _
    have hmult := row_multiplicity C.rule u hu X i.val ω
    obtain ⟨hfloor,hheight⟩ := hk _ hmem
    exact row_exp R (hsg i) (hiso i) hε hℓ hb hheight hj hmult hv.1 hv.2
      (gain_nonneg n (multiplicityAt n i.val) L) (gain_spec hj hL hfloor) (hslack _ hmem)
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hd (i) (him : i < m) : 0 < d i := (hrow ⟨i,him⟩ ω₀).1
  have hsum : ∑ i ∈ range m, d i ≤ (m:ℝ) * D :=
    denominator_sum hn hnm hη hη1 hL.2 hε hℓ v
  have hpos : 0 < ∑ i ∈ range m, d i :=
    sum_pos (fun i hi => hd i (mem_range.mp hi)) (nonempty_range_iff.mpr hm.ne')
  have hD : 0 < D := pos_of_mul_pos_right (hpos.trans_le hsum) (Nat.cast_nonneg m)
  refine ⟨hD, ?_⟩
  have ht := k.probability X (fun i => (hiso i).measurable) hi zero_lt_one hε hu rfl hℓ
    (fun i => -ℓ/d i) (fun i ω => (hrow i ω).2) (x := x)
  apply ht.trans
  apply Real.exp_le_exp.mpr
  rw [sub_eq_add_neg, ← neg_div, ← neg_mul]
  exact add_le_add_right (sum_neg_div_le hD hℓ hd hsum) _

end
end SubGaussian.UnitLower
