import SingularValueBounds.KL.Barrier.Adaptive

/-! # Independent products with a factor bound on the actual range of the past -/
open MeasureTheory ProbabilityTheory Set
namespace SingularValueBounds.KL
variable {Ω S β : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace β]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}

theorem weighted_product_on_range (X : Fin m → Ω → β) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (P : ℕ → Ω → S)
    (hP : ∀ i, @Measurable Ω S (rowPast X i) _ (P i))
    (w : S → ℝ) (hw : Measurable w) (hw0 : ∀ s, 0 ≤ w s) (hinit : ∀ ω, w (P 0 ω) = 1)
    (g : S × β → ℝ) (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hfactor : ∀ (i : Fin m) ω, w (P (i.val+1) ω) = w (P i.val ω) * g (P i.val ω, X i ω))
    (f : ℕ → ℝ)
    (hb : ∀ (i : Fin m) ω, Integrable (fun ξ => g (P i.val ω, X i ξ)) μ ∧
      (∫ ξ, g (P i.val ω, X i ξ) ∂μ) ≤ Real.exp (f i.val)) :
    Integrable (fun ω => w (P m ω)) μ ∧
    (∫ ω, w (P m ω) ∂μ) ≤ Real.exp (∑ i ∈ Finset.range m, f i) := by
  have hmain (i : ℕ) (hle : i ≤ m) :
      Integrable (fun ω => w (P i ω)) μ ∧
        (∫ ω, w (P i ω) ∂μ) ≤ Real.exp (∑ j ∈ Finset.range i, f j) := by
    induction i with
    | zero => simp [hinit]
    | succ i ih =>
      have him : i < m := hle
      let j : Fin m := ⟨i,him⟩
      let A := Set.range (P i)
      let Y : Ω → A := fun ω => ⟨P i ω, ω, rfl⟩
      have hsub : @Measurable Ω A (rowPast X i) _ Y := (hP i).subtype_mk
      obtain ⟨hY,hind⟩ := past_state_independent X hX hi j Y hsub
      obtain ⟨hwint, hwbound⟩ := ih him.le
      let G := fun z : A × β => g (z.1.val, z.2)
      have hG : Measurable G := hg.comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
      have hmap (s : A) : Integrable (fun x => G (s,x)) (μ.map (X j)) ∧
          (∫ x, G (s,x) ∂μ.map (X j)) ≤ Real.exp (f i) := by
        have hsec : Measurable (fun x => G (s,x)) := hG.comp (measurable_const.prodMk measurable_id)
        rcases s with ⟨s, ω, rfl⟩
        constructor
        · exact (integrable_map_measure hsec.aestronglyMeasurable (hX j).aemeasurable).2 (hb j ω).1
        · rw [integral_map (hX j).aemeasurable hsec.aestronglyMeasurable]
          exact (hb j ω).2
      have hstep := independent_weighted_average (P := Y) (w := fun s : A => w s.val) (g := G)
        hY (hX j) hind (hw.comp measurable_subtype_coe) (fun s => hw0 s.val) hwint
        hG (fun z => hg0 (z.1.val,z.2)) (fun s => (hmap s).1) (fun s => (hmap s).2)
      have heq : (fun ω => w (P (i+1) ω)) =
          (fun ω => w (P i ω) * G (Y ω, X j ω)) := funext (hfactor j)
      rw [heq, Finset.sum_range_succ, Real.exp_add, mul_comm _ (Real.exp (f i))]
      exact ⟨hstep.1, hstep.2.trans (mul_le_mul_of_nonneg_left hwbound (Real.exp_nonneg _))⟩
  exact hmain m le_rfl

end SingularValueBounds.KL
