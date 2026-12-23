import Mathlib.Analysis.Calculus.MeanValue
import SingularValueBounds.UnitUpper.Blocks
import SingularValueBounds.UnitUpper.RootOrder
import SingularValueBounds.UnitUpper.Stopping
import SingularValueBounds.UnitUpper.TiltedRows
import SingularValueBounds.UnitUpper.Translations
import SingularValueBounds.UnitUpper.Variation

/-! # Stopping with different row laws and changing measure -/

namespace SubGaussian.UpperTails

section MixedOrder

open Matrix Polynomial Filter Set
open scoped Topology MatrixOrder

/-- A quotient mapping the upper half-plane into its closure is increasing
on each real interval where its denominator is positive. -/
private lemma quotient_monotone {p q : ℝ[X]} {x : ℝ}
    (h : ∀ z : ℂ, 0 < z.im → 0 ≤ (aeval z q / aeval z p).im) (hp : Above p x) :
    MonotoneOn (fun t => q.eval t / p.eval t) (Ici x) := by
  let d := fun t => (q.derivative.eval t * p.eval t - q.eval t * p.derivative.eval t) /
    (p.eval t)^2
  have hd (t) (ht : t ∈ Ici x) : HasDerivAt (fun y => q.eval y / p.eval y) (d t) t :=
    (q.hasDerivAt t).div (p.hasDerivAt t) (hp _ ht).ne'
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Ici _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  let f := fun z : ℂ => aeval z q / aeval z p
  have he (P : ℝ[X]) : aeval (t : ℂ) P = Complex.ofReal (P.eval t) :=
    Polynomial.aeval_ofReal P t
  have hp₀ : aeval (t : ℂ) p ≠ 0 := by
    rw [he]
    exact Complex.ofReal_ne_zero.mpr (hp _ (interior_subset ht)).ne'
  have hf : HasDerivAt f (d t : ℂ) (t : ℂ) := by
    convert! (q.hasDerivAt_aeval (t : ℂ)).div (p.hasDerivAt_aeval (t : ℂ)) hp₀ using 1
    simp only [he, d, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
  have hpath : HasDerivAt (fun y : ℝ => (t:ℂ) + y * Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I).const_add (t:ℂ)
  have hcomp := hf.comp_of_eq 0 hpath (by simp)
  have hin : HasDerivAt (fun y : ℝ => (f (t + y * Complex.I)).im) (d t) 0 := by
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
    simp at hi
    exact hi
  apply ge_of_tendsto hin.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy₀ : 0 < y := hy
  have hre : (f (t:ℂ)).im = 0 := by unfold f; rw [he, he, ← Complex.ofReal_div]; simp
  simp only [zero_add, Complex.ofReal_zero, zero_mul, add_zero, hre, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hy₀.le) (h _ (by simpa using hy₀))

variable {n : ℕ} {a : ShiftAlg n} {x : ℝ}
    {B S : Matrix (Fin n) (Fin n) ℝ}

lemma StableRows.ratio_mono (ha : StableRows a) (hb : B.PosSemidef) (hs : S.PosSemidef)
    (hp : Above (mixedPoly B a) x) :
    MonotoneOn (fun t => (mixedPoly B (a * delta S)).eval t / (mixedPoly B a).eval t)
      (Ici x) := by
  refine quotient_monotone ?_ hp
  intro z hz
  have hy := (upperMatrix.scalar (n := n) hz).sub hb (z := 1) (by simp)
  rw [one_smul] at hy
  rw [← complexValue_poly, ← complexValue_poly]
  rcases ha.direction hy hs with he | he
  · rw [he]; simp
  · exact he.le

lemma StableRows.delta_nonpos (ha : StableRows a) (hb : B.PosSemidef) (hs : S.PosSemidef)
    (hp : Above (mixedPoly B a) x) :
    (mixedPoly B (a * delta S)).eval x ≤ 0 := by
  have ht := (ha.delta_limit B hs).div (ha.monic B) one_ne_zero
  rw [zero_div] at ht
  have h : (mixedPoly B (a * delta S)).eval x / (mixedPoly B a).eval x ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop x, eventually_gt_atTop (0:ℝ)] with y hy hy₀
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ (pow_ne_zero n hy₀.ne')]
    exact ha.ratio_mono hb hs hp (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  simpa using (div_le_iff₀ hp.pos).mp h

/-- Removing a positive semidefinite factor preserves positivity on the ray. -/
lemma StableRows.remove (ha : StableRows a) (hb : B.PosSemidef) (hs : S.PosSemidef)
    (hp : Above (mixedPoly B (a * (1 + delta S))) x) : Above (mixedPoly B a) x := by
  by_contra hbad
  let T := {t : ℝ | x ≤ t ∧ (mixedPoly B a).eval t ≤ 0}
  have hne : T.Nonempty := by
    unfold Above at hbad
    push Not at hbad
    exact hbad
  have hbd : BddAbove T := by
    obtain ⟨u, hu⟩ := eventually_atTop.1 (((ha.monic B).eventually_const_lt zero_lt_one).and
      (eventually_gt_atTop (0:ℝ)))
    refine ⟨u, fun t ht => le_of_not_gt fun h => ?_⟩
    obtain ⟨ht₁, ht₂⟩ := hu t h.le
    exact ht₁.not_ge (div_nonpos_of_nonpos_of_nonneg ht.2 (by positivity))
  have hc : IsClosed T := isClosed_Ici.inter (isClosed_le (mixedPoly B a).continuous continuous_const)
  obtain ⟨hx, he⟩ := hc.csSup_mem hne hbd
  have hlim := (mixedPoly B (a * delta S)).continuous.continuousWithinAt
    (x := sSup T) (s := Ioi (sSup T))
  have hn : (mixedPoly B (a * delta S)).eval (sSup T) ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ha.delta_nonpos hb hs (fun y hy => ?_)
    have hty := lt_of_lt_of_le (show sSup T < t from ht) hy
    exact lt_of_not_ge fun h => hty.not_ge (le_csSup hbd ⟨hx.trans hty.le, h⟩)
  have h := hp _ hx
  rw [mul_add, mul_one, map_add, eval_add] at h
  exact h.not_ge (add_nonpos he hn)

lemma StableRows.extend (ha : StableRows a) (hb : B.PosSemidef) (hs : S.PosSemidef)
    (hp : Above (mixedPoly B a) x)
    (hx : 0 < (mixedPoly B (a * (1 + delta S))).eval x) :
    Above (mixedPoly B (a * (1 + delta S))) x := by
  intro y hy
  rw [mul_add, mul_one, map_add, eval_add] at hx ⊢
  have h := ha.ratio_mono hb hs hp (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  rw [div_le_div_iff₀ hp.pos (hp y hy)] at h
  apply pos_of_mul_pos_left _ hp.pos.le
  linarith only [h, mul_pos hx (hp y hy)]

end MixedOrder

section MixedPayoff

open MeasureTheory ProbabilityTheory Matrix Polynomial Set
open scoped MatrixOrder ENNReal

noncomputable section

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

lemma continuous_mixed (a : ShiftAlg n) :
    Continuous (fun p : Mat × ℝ => (mixedPoly p.1 a).eval p.2) := by
  induction a using shift_induction with
  | atom M =>
    simp only [mixedPoly_shift, Matrix.eval_charpoly, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal]
    fun_prop
  | add a b ha hb => simp only [map_add, eval_add]; exact ha.add hb
  | smul c a ha => simp only [map_smul, eval_smul]; exact (continuous_const (y := c)).smul ha

/-- The ray test is measurable by testing on a countable exhaustion by
compact intervals. No selection of a largest root is needed. -/
lemma measurable_above (a : ShiftAlg n) (x : ℝ) :
    MeasurableSet {B : Mat | Above (mixedPoly B a) x} := by
  let T (k : ℕ) := {B : Mat | ∀ t ∈ Icc x (k:ℝ), 0 < (mixedPoly B a).eval t}
  have hT (k : ℕ) : IsOpen (T k) := by
    let J := Icc x (k:ℝ)
    let K := {p : Mat × J | (mixedPoly p.1 a).eval (p.2:ℝ) ≤ 0}
    have h : IsClosed K :=
      isClosed_le ((continuous_mixed a).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
    have : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
    have he : T k = (Prod.fst '' K)ᶜ := by
      ext B
      simp [K, T, J]
    rw [he]
    exact (isClosedMap_fst_of_compactSpace K h).isOpen_compl
  have he : {B : Mat | Above (mixedPoly B a) x} = ⋂ k, T k := by
    ext B
    rw [mem_iInter]
    constructor
    · exact fun h k y hy => h y hy.1
    · intro h t ht
      obtain ⟨k,hk⟩ := exists_nat_gt t
      exact h k t ⟨ht,hk.le⟩
  rw [he]
  exact MeasurableSet.iInter fun k => (hT k).measurableSet

def mixedPayoff (a : ShiftAlg n) (x : ℝ) (B : Mat) : ℝ≥0∞ :=
  {M | M.PosSemidef ∧ Above (mixedPoly M a) x}.indicator
    (fun M => ENNReal.ofReal ((mixedPoly M a).eval x)) B

lemma measurable_mixedPayoff (a : ShiftAlg n) (x : ℝ) : Measurable (mixedPayoff a x) := by
  have hm : Continuous (fun B : Mat => (mixedPoly B a).eval x) :=
    (continuous_mixed a).comp (continuous_id.prodMk continuous_const)
  exact hm.measurable.ennreal_ofReal.indicator
    (Matrix.isClosed_setOf_posSemidef.measurableSet.inter (measurable_above a x))

lemma mixedPayoff_eq {a : ShiftAlg n} {x : ℝ} {B : Mat}
    (hb : B.PosSemidef) (hp : Above (mixedPoly B a) x) :
    mixedPayoff a x B = ENNReal.ofReal ((mixedPoly B a).eval x) :=
  Set.indicator_of_mem (show B ∈ {M : Mat | M.PosSemidef ∧ Above (mixedPoly M a) x} from ⟨hb,hp⟩) _

lemma mixedPayoff_rank {a : ShiftAlg n} {x : ℝ} {B : Mat} (ha : StableRows a)
    (hb : B.PosSemidef) (hp : Above (mixedPoly B a) x) (v : Fin n → ℝ) :
    mixedPayoff a x (B + rowGram v) =
      ENNReal.ofReal ((mixedPoly (B + rowGram v) a).eval x) := by
  have hv : (rowGram v).PosSemidef := by simpa [rowGram] using posSemidef_vecMulVec_self_star v
  by_cases ht : 0 < (mixedPoly (B + rowGram v) a).eval x
  · apply mixedPayoff_eq (hb.add hv)
    unfold rowGram at ht ⊢
    rw [← mixedPoly_rank] at ht ⊢
    exact ha.extend hb hv hp ht
  · rw [mixedPayoff, Set.indicator_of_notMem, ENNReal.ofReal_of_nonpos (le_of_not_gt ht)]
    exact fun h => ht h.2.pos

end

end MixedPayoff

section MixedOneRow

open MeasureTheory ProbabilityTheory Polynomial Matrix
open scoped MatrixOrder ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {v : Ω → Fin n → ℝ} {a : ShiftAlg n} {x : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- With heterogeneous rows, each row contributes its own second moment
to the next conditional mean. -/
lemma mixed_row_integral (hv : ∀ j, MemLp (fun ω => v ω j) 2 μ)
    (a : ShiftAlg n) (B : Mat) (x : ℝ) :
    let R := Matrix.of fun j k => ∫ ω, v ω j * v ω k ∂μ
    let f := fun ω => (mixedPoly (B + rowGram (v ω)) a).eval x
    Integrable f μ ∧ (∫ ω, f ω ∂μ) = (mixedPoly B (a * (1 + delta R))).eval x := by
  intro R f
  let L : ShiftAlg n →ₗ[ℝ] ℝ := (aeval x).toLinearMap.comp (mixedPoly B)
  have he (w : Fin n → ℝ) : (mixedPoly (B + rowGram w) a).eval x =
      L (a * (1 + delta (vecMulVec w w))) := by
    rw [rowGram, ← mixedPoly_rank]
    rfl
  let D := fun i j => L (a * (shift (Matrix.single i j 1) - 1))
  have hform (M : Mat) : L (a * (1 + delta M)) =
      L a + ∑ i, ∑ j, M i j * D i j := by
    simp only [D, delta_apply, mul_add, mul_one, Finset.mul_sum, mul_smul_comm,
      map_add, map_sum, map_smul, smul_eq_mul]
  change Integrable f μ ∧ _ = L (a * (1 + delta R))
  have hI (i j) : Integrable (fun ω => v ω i * v ω j * D i j) μ :=
    ((hv i).integrable_mul (hv j)).mul_const _
  have hrow (i) : Integrable (fun ω => ∑ j, v ω i * v ω j * D i j) μ :=
    integrable_finsetSum _ fun j _ => hI i j
  unfold f
  simp_rw [he, hform, vecMulVec_apply]
  have hint := integrable_finsetSum Finset.univ fun i _ => hrow i
  refine ⟨(integrable_const _).add hint, ?_⟩
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun i _ => hrow i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hI i j)]
  simp only [integral_mul_const, R, Matrix.of_apply]

/-- Domination by a larger second moment gives the required inequality
before the positive part removes a first crossing. -/
lemma mixed_one_row (ha : StableRows a) (hv : ∀ j, MemLp (fun ω => v ω j) 2 μ)
    {S : Mat} (hs : S.PosSemidef)
    (hle : (Matrix.of fun j k => ∫ ω, v ω j * v ω k ∂μ) ≤ S) (B : Mat) :
    mixedPayoff (a * (1 + delta S)) x B ≤
      ∫⁻ ω, mixedPayoff a x (B + rowGram (v ω)) ∂μ := by
  by_cases ht : B.PosSemidef ∧ Above (mixedPoly B (a * (1 + delta S))) x
  · have hp := ha.remove ht.1 hs ht.2
    let R := Matrix.of fun j k => ∫ ω, v ω j * v ω k ∂μ
    have hd : (S - R).PosSemidef := Matrix.le_iff.mp hle
    have hnon := ha.delta_nonpos ht.1 hd hp
    rw [map_sub, mul_sub, map_sub, eval_sub] at hnon
    have hstep : (mixedPoly B (a * (1 + delta S))).eval x ≤
        (mixedPoly B (a * (1 + delta R))).eval x := by
      simp only [mul_add, mul_one, map_add, eval_add]
      exact add_le_add le_rfl (sub_nonpos.mp hnon)
    obtain ⟨hint, hmean⟩ := mixed_row_integral hv a B x
    rw [mixedPayoff_eq ht.1 ht.2]
    simp_rw [mixedPayoff_rank ha ht.1 hp]
    refine (ENNReal.ofReal_le_ofReal hstep).trans ?_
    rw [← hmean, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      ENNReal.ofReal_toReal_le
  · rw [mixedPayoff, Set.indicator_of_notMem]
    · exact bot_le
    · exact ht

end MixedOneRow

section MixedStopping

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped MatrixOrder ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s : ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Integrate the updated payoff one row at a time. The induction keeps
the unexposed operators in a single product. -/
theorem mixed_iteration (hi : iIndepFun (fun i ω => A ω i) μ)
    (ha : ∀ i j, MemLp (fun ω => A ω i j) 2 μ)
    (S : Fin m → Mat) (hS : ∀ i, (S i).PosSemidef)
    (hle : ∀ i, (Matrix.of fun j k => ∫ ω, A ω i j * A ω i k ∂μ) ≤ S i) (x : ℝ) :
    mixedPayoff (∏ i, (1 + delta (S i))) x 0 ≤
      ∫⁻ ω, mixedPayoff 1 x ((A ω)ᵀ * A ω) ∂μ := by
  let R := fun i (ω : Ω) => rowGram (A ω i)
  let T := fun i => 1 + delta (S i)
  have hm : ∀ i, AEMeasurable (fun ω => A ω i) μ :=
    fun i => aemeasurable_pi_lambda _ (fun j => (ha i j).aemeasurable)
  have hrow : Measurable (rowGram (n := n)) :=
    Matrix.measurable_iff.mpr fun j k => (measurable_pi_apply j).mul (measurable_pi_apply k)
  have hR : ∀ i, AEMeasurable (R i) μ := fun i => hrow.comp_aemeasurable (hm i)
  have hind : iIndepFun R μ := hi.comp (fun _ => rowGram) (fun _ => hrow)
  have h (J : Finset (Fin m)) (a : ShiftAlg n) (hstable : StableRows a) :
      mixedPayoff (a * ∏ i ∈ J, T i) x 0 ≤
        ∫⁻ ω, mixedPayoff a x ((∑ i ∈ J, R i) ω) ∂μ := by
    induction J using Finset.induction_on generalizing a with
    | empty => simp
    | @insert i J hiJ ih =>
      have hsum : AEMeasurable (∑ i ∈ J, R i) μ := Finset.aemeasurable_sum _ fun j _ => hR j
      have hsep := hind.indepFun_finsetSum_of_notMem₀ hR hiJ
      rw [Finset.prod_insert hiJ, ← mul_assoc, Finset.sum_insert hiJ, add_comm (R i)]
      refine (ih (a * T i) (hstable.add (hS i))).trans ?_
      simp only [Pi.add_apply]
      rw [lintegral_indep_add hsum (hR i) hsep (measurable_mixedPayoff a x)]
      exact lintegral_mono fun ω => mixed_one_row hstable (ha i) (hS i) (hle i) _
  have hg (ω : Ω) : (∑ i, R i) ω = (A ω)ᵀ * A ω := by
    ext j k
    simp [R, rowGram, Finset.sum_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec]
  simpa only [T, one_mul, hg] using h Finset.univ 1 stable_one

/-- On the final matrix the ray test is exactly the strict success event.
If the event fails, the square of the top singular value is a root. -/
lemma mixed_terminal (hn : 1 ≤ n) (B : Matrix (Fin m) (Fin n) ℝ) {t : ℝ} (ht : 0 < t) :
    mixedPayoff 1 (t^2) (Bᵀ * B) =
      if NLAlib.singularValues B 0 < t then ENNReal.ofReal ((Bᵀ * B).charpoly.eval (t^2)) else 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  split
  next hB =>
    have h : Above (mixedPoly (Bᵀ * B) 1) (t^2) := by
      intro y hy
      have hp := lt_of_lt_of_le (sq_pos_of_pos ht) hy
      have hty : t ≤ √y := (Real.le_sqrt ht.le hp.le).mpr hy
      have hd := ((posDef_sub_gram_iff B (Real.sqrt_pos.mpr hp)).mpr (hB.trans_le hty)).det_pos
      rw [mixedPoly_one, Matrix.eval_charpoly]
      rwa [Real.sq_sqrt hp.le] at hd
    have hpos : (Bᵀ * B).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
    rw [mixedPayoff_eq hpos h, mixedPoly_one]
  next hB =>
    apply Set.indicator_of_notMem
    intro hv
    have h := hv.2 _ (pow_le_pow_left₀ ht.le (not_lt.mp hB) 2)
    rw [mixedPoly_one, gram_root] at h
    exact lt_irrefl _ h

/-- The stopped mixed determinant inequality, allowing a separate upper
bound on the second moment of each row. -/
theorem mixed_stopped (hn : 1 ≤ n) (hs : 0 < s) (hi : iIndepFun (fun i ω => A ω i) μ)
    (ha : ∀ i j, MemLp (fun ω => A ω i j) 2 μ)
    (S : Fin m → Mat) (hS : ∀ i, (S i).PosSemidef)
    (hle : ∀ i, (Matrix.of fun j k => ∫ ω, A ω i j * A ω i k ∂μ) ≤ S i)
    (hpos : Above (mixedPoly 0 (∏ i, (1 + delta (S i)))) ((√m + √n + s)^2))
    (hint : IntegrableOn (fun ω => ((A ω)ᵀ * A ω).charpoly.eval ((√m+√n+s)^2)) (below A s) μ) :
    (mixedPoly 0 (∏ i, (1 + delta (S i)))).eval ((√m+√n+s)^2) ≤
      ∫ ω in below A s, ((A ω)ᵀ * A ω).charpoly.eval ((√m+√n+s)^2) ∂μ := by
  let t := √m+√n+s
  have ht : 0 < t := by unfold t; positivity
  let D := fun ω => ((A ω)ᵀ * A ω).charpoly.eval (t^2)
  have hA : AEMeasurable A μ :=
    aemeasurable_pi_lambda _ fun i => aemeasurable_pi_lambda _ fun j => (ha i j).aemeasurable
  have he : NullMeasurableSet (below A s) μ := by
    simp only [below, NLAlib.singularValues_zero_eq_specNorm]
    exact nullMeasurableSet_lt (NLAlib.continuous_specNorm.measurable.comp_aemeasurable hA)
      aemeasurable_const
  have hnn : 0 ≤ᵐ[μ.restrict (below A s)] D := by
    filter_upwards [ae_restrict_mem₀ he] with ω hω
    change 0 ≤ D ω
    rw [show D ω = _ from Matrix.eval_charpoly ((A ω)ᵀ * A ω) (t^2)]
    exact ((posDef_sub_gram_iff (A ω) ht).mpr hω).det_pos.le
  have hh (ω : Ω) : mixedPayoff 1 (t^2) ((A ω)ᵀ * A ω) =
      (below A s).indicator (fun ω => ENNReal.ofReal (D ω)) ω := by
    rw [mixed_terminal hn _ ht]
    by_cases h : ω ∈ below A s
    · rw [Set.indicator_of_mem h, if_pos (show NLAlib.singularValues (A ω) 0 < t from h)]
    · rw [Set.indicator_of_notMem h, if_neg (show ¬ NLAlib.singularValues (A ω) 0 < t from h)]
  have h := mixed_iteration hi ha S hS hle (t^2)
  simp_rw [hh] at h
  rw [mixedPayoff_eq Matrix.PosSemidef.zero hpos, lintegral_indicator₀ he,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn)] at h
  exact h

end MixedStopping

section TiltedStopping

open MeasureTheory ProbabilityTheory NLAlib Real
open scoped Matrix MatrixOrder

local notation "E" => EuclideanSpace ℝ
variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {v : E (Fin n)} {s y k : ℝ}
    (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)

include hi hsg

/-- On the strict success event, the matrix tilt is bounded by a
deterministic constant, so the final determinant is integrable. -/
theorem jointTilt_payoff_integrable (s : ℝ) (hy : 0 ≤ y) (hy' : y < 1) (hv : ‖v‖ = 1) :
    let x := (√m+√n+s)^2
    IntegrableOn (fun ω => ((A ω)ᵀ * A ω).charpoly.eval x) (below A s) (jointTilt μ A y v) := by
  intro x
  let S := below A s
  let P := fun ω => ((A ω)ᵀ * A ω).charpoly.eval x
  have hA : AEMeasurable A μ := aemeasurable_pi_lambda _ fun i => (hsg i).aemeasurable
  have hS : NullMeasurableSet S μ := by
    simp only [S, below, singularValues_zero_eq_specNorm]
    exact nullMeasurableSet_lt (continuous_specNorm.measurable.comp_aemeasurable hA)
      aemeasurable_const
  have hP : Integrable P μ := (det_memLp hsg x).integrable (by norm_num)
  have hF := joint_weight_integrable hi hsg hy' hv
  have hint : Integrable (S.indicator P) (jointTilt μ A y v) := by
    rw [jointTilt, integrable_tilted_iff hF]
    refine (hP.norm.const_mul (exp (y*x/2))).mono'
      (hF.aestronglyMeasurable.smul (hP.indicator₀ hS).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h, joint_weight, smul_eq_mul, norm_mul, sphericalWeight,
        norm_of_nonneg (exp_pos _).le]
      have hnorm := norm_toLp_mulVec_le (A ω) v.ofLp
      rw [WithLp.toLp_ofLp, hv, mul_one, ← singularValues_zero_eq_specNorm] at hnorm
      have hx := pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans
        (le_of_lt (show singularValues (A ω) 0 < √m + √n + s from h))) 2
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hy) (by norm_num))) (norm_nonneg _)
    · rw [Set.indicator_of_notMem h, smul_zero, norm_zero]
      exact mul_nonneg (exp_pos _).le (norm_nonneg _)
  exact (hint.integrableOn (s := S)).congr ((ae_restrict_mem₀
    (hS.mono_ac (tilted_absolutelyContinuous μ (jointLambda A y v)))).mono
      fun _ h => Set.indicator_of_mem h P)

/-- The shifted moments dominate the actual second moments under the joint
tilt. A stopped-polynomial bound therefore transfers to the original law. -/
theorem tilted_stopped (hn : 1 ≤ n) (hs : 0 < s)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hy : 0 < y) (hy' : y ≤ 1/2) (hk : 0 < k) (hv : ‖v‖ = 1) :
    let S := fun i => shiftedRow μ (fun ω => A ω i) (y/(1-y)) k v
    let x := (√m+√n+s)^2
    let L := ∑ i, rowLoss μ (fun ω => A ω i) y v
    Above (mixedPoly 0 (∏ i, (1 + delta (S i)))) x →
    exp (-L) * (mixedPoly 0 (∏ i, (1 + delta (S i)))).eval x ≤
      (1-y)^((m:ℝ)/2) * ∫ ω in below A s,
        sphericalWeight y (A ω) v * ((A ω)ᵀ * A ω).charpoly.eval x ∂μ := by
  intro S x L hpos
  have hβ : y < 1 := by linarith
  have hp : 0 < 1-y := sub_pos.mpr hβ
  have ht : 0 < y/(1-y) := by positivity
  have ht' : y/(1-y) ≤ 1 := (div_le_one hp).mpr (by linarith)
  have he : y/(1-y) / (1+y/(1-y)) = y := by field_simp; ring
  have := jointTilt_probability hi hsg hβ hv
  obtain ⟨hi', ha, hR⟩ := jointTilt_rows hi hsg hv hy'
  have hS (i) : (S i).PosSemidef :=
    (shiftedRow_posDef (hiso i) (hsg i) ht ht' hk hv).posSemidef
  have hle (i) : (Matrix.of fun j k =>
      ∫ ω, A ω i j * A ω i k ∂jointTilt μ A y v) ≤ S i := by
    rw [hR i]
    have h := shiftedRow_dominates μ (fun ω => A ω i) (y/(1-y)) hk hv
    rw [he] at h
    exact h
  have h := mixed_stopped hn hs hi' ha S hS hle hpos (jointTilt_payoff_integrable hi hsg s hy.le hβ hv)
  rw [← joint_change_of_measure hi hsg hβ hv _ (fun ω => ((A ω)ᵀ * A ω).charpoly.eval x)]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

/-- At each radius, the remaining comparison involves only deterministic
polynomials in the shifted second moments of the individual rows. -/
theorem tilted_estimate_of_shifted (hn : 1 ≤ n) (hnm : n ≤ m)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hnear : NearRegime m n s) (hy : y ∈ radii m n) {d : ℝ} (hd : 0.66 ≤ d) (hd' : d ≤ 0.75)
    (hdet : let x := (√m+√n+s)^2
            let k := √((n:ℝ)/m)
            let h := ((√m+√n)/(√m*√n))^(2/3:ℝ)
            let q := (evolve m (Polynomial.X^n)).eval x
            let B := 1 - y/((1-y)*k)*sharpRatio m n x
            ∀ v : E (Fin n), ‖v‖ = 1 →
              let S := fun i => shiftedRow μ (fun ω => A ω i) (y/(1-y)) k v
              let P := mixedPoly 0 (∏ i, (1 + delta (S i)))
              let L := ∑ i, rowLoss μ (fun ω => A ω i) y v
              L ≤ 5 → Above P x ∧
                exp (L - tiltExponent h d L (averageBlock μ A y k v).trace) * (q*B) ≤ P.eval x) :
    TiltedEstimate μ A s y := by
  apply tilted_estimate_of_pointwise hn hnm hiso hsg hnear hy hd hd'
  intro x k h q B v hv L hL
  obtain ⟨hy₀, hy', _, hw'⟩ := radii_bounds hn hnm hnear hy
  obtain ⟨hp, hb⟩ := hdet v hv hL
  have hs := hnear.positive
  have hx : (√m+√n)^2 < x :=
    pow_lt_pow_left₀ (lt_add_of_pos_right _ hs) (by positivity) (by decide)
  have hq : 0 < q := evolve_X_pow_pos hn hnm le_rfl hx
  have hm := hn.trans hnm
  have hk : 0 < k := by unfold k; positivity
  have hB : 0 < B := by
    have hl : y/((1-y)*k) * sharpRatio m n x ≤ sharpRatio m n x :=
      mul_le_of_le_one_left (sharpRatio_bounds hnm hx.le).1 hw'
    have hscale : 0.60*h ≤ 1 - sharpRatio m n x := hnear.gap
    have hh : 0 < h := by unfold h; positivity
    unfold B
    linarith only [hscale, hh, hl]
  have hst := tilted_stopped hi hsg hn hs hiso hy₀ hy'.le hk hv hp
  rw [le_div_iff₀ (mul_pos hq hB)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb (exp_pos (-L)).le).trans hst)
  let Z := tiltExponent h d L (averageBlock μ A y k v).trace
  change exp (-Z) * (q*B) ≤ exp (-L) * (exp (L-Z) * (q*B))
  rw [← mul_assoc (exp (-L)), ← exp_add, show -L + (L-Z) = -Z by ring]

end TiltedStopping

end SubGaussian.UpperTails
