import Mathlib

/-! # §2, bounding the sum of shifts

Lists store indices newest first. Each state is computed from just the rows already
seen. The product integral below is the integrated conditional expectation step.
In particular, no regularity of the sample space is needed.
-/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

noncomputable section
namespace SubGaussian.Manuscript

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E Z P : Type*} [MeasurableSpace E] [MeasurableSpace Z] [MeasurableSpace P]

/-- The one-step estimate. Work on the law of the past and that of a fresh row
to keep the pointwise conditional bound on the original sample space. -/
theorem independent_step {X : Ω → P} {Y : Ω → E}
    (hx : AEMeasurable X μ) (hy : AEMeasurable Y μ) (hi : IndepFun X Y μ)
    {f : P × E → ℝ} (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    {g : P → ℝ} (hg : Measurable g) (hgi : Integrable (fun ω => g (X ω)) μ)
    (h : ∀ x, Integrable (fun ω => f (x, Y ω)) μ ∧ (∫ ω, f (x, Y ω) ∂μ) ≤ g x) :
    Integrable (fun ω => f (X ω, Y ω)) μ ∧
      (∫ ω, f (X ω, Y ω) ∂μ) ≤ ∫ ω, g (X ω) ∂μ := by
  have hgm : Integrable g (μ.map X) :=
    (integrable_map_measure hg.aestronglyMeasurable hx).mpr hgi
  have hs (x : P) : Measurable fun y => f (x, y) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hb (x : P) : (∫ y, f (x, y) ∂μ.map Y) ≤ g x := by
    rw [integral_map hy (hs x).aestronglyMeasurable]
    exact (h x).2
  have hm : Integrable f ((μ.map X).prod (μ.map Y)) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨.of_forall fun x =>
      (integrable_map_measure (hs x).aestronglyMeasurable hy).mpr (h x).1, ?_⟩
    refine hgm.mono' hf.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    rw [abs_of_nonneg (integral_nonneg fun y => hn (x, y))]
    exact hb x
  have he := hi.map_prod_eq_prod_map_map hx hy
  have hxy := hx.prodMk hy
  constructor
  · apply (integrable_map_measure hf.aestronglyMeasurable hxy).mp
    rwa [he]
  · rw [← integral_map hxy hf.aestronglyMeasurable, he, integral_prod f hm,
      ← integral_map hx hg.aestronglyMeasurable]
    exact integral_mono hm.integral_prod_left hgm hb

variable {ι : Type*}

/-- The empty history has the prescribed initial state. The head is the last update. -/
def walk (step : Z → E → Z) (z : Z) (x : ι → E) : List ι → Z
  | [] => z
  | i :: l => step (walk step z x l) (x i)

variable {step : Z → E → Z} {z : Z}

theorem walk_measurable (hs : Measurable (Function.uncurry step)) (l : List ι) :
    Measurable (fun x : ι → E => walk step z x l) := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih => exact hs.comp (ih.prodMk (measurable_pi_apply i))

omit [MeasurableSpace E] [MeasurableSpace Z] in
theorem walk_congr (x y : ι → E) (l : List ι) (h : ∀ i ∈ l, x i = y i) :
    walk step z x l = walk step z y l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [walk, walk, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), h i (by simp)]

/-- A deterministic input for the past. Unused coordinates can be filled with zero. -/
def fillPast [DecidableEq ι] [Zero E] (l : List ι) (x : l.toFinset → E) (j : ι) : E :=
  if hj : j ∈ l.toFinset then x ⟨j, hj⟩ else 0

theorem measurable_fillPast [DecidableEq ι] [Zero E] (l : List ι) :
    Measurable (fillPast (E := E) l) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j ∈ l.toFinset
  · simpa only [fillPast, dif_pos h] using
      (measurable_pi_apply (⟨j, h⟩ : l.toFinset) : Measurable fun x : l.toFinset → E => x ⟨j, h⟩)
  · simp only [fillPast, dif_neg h]
    exact measurable_const

/-- Iteration for a nonnegative weight on the current state. The one-step estimate
is required only at reachable states, for each row law separately. -/
theorem walk_bound [DecidableEq ι] [Zero E] {X : ι → Ω → E} (hi : iIndepFun X μ)
    (hx : ∀ i, AEMeasurable (X i) μ) (hs : Measurable (Function.uncurry step))
    (w : ℕ → Z → ℝ) (hw : ∀ k, Measurable (w k)) (hn : ∀ k s, 0 ≤ w k s)
    (hz : w 0 z = 1) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (i : ι) (l : List ι) (x : ι → E),
      let s := walk step z x l
      Integrable (fun ω => w (l.length + 1) (step s (X i ω))) μ ∧
        (∫ ω, w (l.length + 1) (step s (X i ω)) ∂μ) ≤ b * w l.length s)
    (l : List ι) (hl : l.Nodup) :
    Integrable (fun ω => w l.length (walk step z (fun j => X j ω) l)) μ ∧
      (∫ ω, w l.length (walk step z (fun j => X j ω) l) ∂μ) ≤ b ^ l.length := by
  induction l with
  | nil => simp [walk, hz]
  | cons i l ih =>
    obtain ⟨hi', hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨hiw, hbw⟩ := ih hl'
    let past := fun ω (j : l.toFinset) => X j ω
    let prev := fun y : l.toFinset → E => walk step z (fillPast l y) l
    have hp : Measurable prev := (walk_measurable hs l).comp (measurable_fillPast l)
    have he (ω : Ω) : prev (past ω) = walk step z (fun j => X j ω) l := by
      refine walk_congr _ _ _ fun j hj => ?_
      simp [fillPast, hj, past]
    have hmeas : AEMeasurable past μ := aemeasurable_pi_lambda _ fun j => hx j
    have hind : IndepFun past (X i) μ := by
      have hd : Disjoint l.toFinset ({i} : Finset ι) := by simpa
      exact (hi.indepFun_finset₀ _ _ hd hx).comp measurable_id
        (measurable_pi_apply (⟨i, by simp⟩ : ({i} : Finset ι)))
    let f := fun y : (l.toFinset → E) × E => w (l.length + 1) (step (prev y.1) y.2)
    let g := fun y => b * w l.length (prev y)
    have hf : Measurable f :=
      (hw _).comp (hs.comp ((hp.comp measurable_fst).prodMk measurable_snd))
    have hg : Measurable g := measurable_const.mul ((hw _).comp hp)
    have hgi : Integrable (fun ω => g (past ω)) μ := by
      simpa only [g, he] using hiw.const_mul b
    obtain ⟨hfi, hfb⟩ := independent_step hmeas (hx i) hind hf (fun _ => hn _ _)
      hg hgi (fun y => h i l (fillPast l y))
    simp only [f, g, he, integral_const_mul] at hfi hfb
    rw [List.length_cons, pow_succ']
    exact ⟨hfi, hfb.trans (mul_le_mul_of_nonneg_left hbw hb)⟩

omit [IsProbabilityMeasure μ] in
/-- Markov's inequality, retaining equality in the exceptional event. -/
theorem exponential_markov {S : Ω → ℝ} {t B : ℝ} (ht : 0 < t)
    (hi : Integrable (fun ω => exp (t * S ω)) μ)
    (hb : (∫ ω, exp (t * S ω) ∂μ) ≤ exp B) (x : ℝ) :
    μ.real {ω | x ≤ S ω} ≤ exp (-t * x + B) := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω => (exp_pos (t * S ω)).le) hi (exp (t * x))
  simp only [exp_le_exp, mul_le_mul_iff_right₀ ht] at hm
  rw [neg_mul, add_comm, ← sub_eq_add_neg, Real.exp_sub, le_div_iff₀ (exp_pos _), mul_comm]
  exact hm.trans hb

end SubGaussian.Manuscript
