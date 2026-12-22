import SingularValueBounds.KL.Barrier.MixedCorrections
import SingularValueBounds.KL.Barrier.MixedEnvelope

open Set Filter
open scoped BigOperators Matrix Topology

namespace SingularValueBounds.KL

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def traceShape (R : PositiveResolvent ι) : ℝ :=
  Matrix.trace R.1 / (frobenius R.1 * Real.sqrt (Fintype.card ι))

lemma traceShape_pos (R : PositiveResolvent ι) : 0 < traceShape R := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact div_pos (trace_pos R.2) (mul_pos (frobenius_pos R.2) (Real.sqrt_pos.mpr hn))

lemma traceShape_le_one (R : PositiveResolvent ι) : traceShape R ≤ 1 := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hroot := Real.sqrt_pos.mpr hn
  have htrace := trace_pos R.2
  have hF := frobenius_pos R.2
  have h := (frobenius_trace_ratio_bounds R.2).1
  have hh := (div_le_div_iff₀ hroot htrace).mp h
  exact (div_le_one (mul_pos hF hroot)).mpr (by linarith only [hh])

lemma continuous_traceShape : Continuous (traceShape (ι := ι)) := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold traceShape
  refine Continuous.div (by fun_prop)
    ((continuous_frobenius.comp continuous_subtype_val).mul continuous_const) ?_
  intro R
  exact mul_ne_zero (frobenius_pos R.2).ne' (Real.sqrt_pos.mpr hn).ne'

omit [DecidableEq ι] [Nonempty ι] in
private lemma hasDerivAt_reciprocalTrace (e : ι → ℝ) {x : ℝ}
    (hx : x ∈ aboveSpectrum e) (p : ℕ) :
    HasDerivAt (reciprocalTrace e p) (-(p : ℝ) * reciprocalTrace e (p+1) x) x := by
  have h (i : ι) :
      HasDerivAt (fun x => ((x-e i)⁻¹)^p) (-(p:ℝ) * ((x-e i)⁻¹)^(p+1)) x := by
    have hx' : 0 < x - e i := sub_pos.mpr (hx i)
    have hi : HasDerivAt (fun x => (x-e i)⁻¹) (-((x-e i)⁻¹)^2) x := by
      convert! ((hasDerivAt_id x).sub_const (e i)).inv hx'.ne' using 1
      all_goals try simp
      all_goals ring
    cases p with
    | zero => simpa only [pow_zero, Nat.cast_zero, neg_zero, zero_mul] using
        hasDerivAt_const x (1 : ℝ)
    | succ p =>
      convert! hi.pow (p+1) using 1
      rw [Nat.add_one_sub_one, show p + 1 + 1 = p + 2 from rfl, pow_add]
      ring
  have hd := HasDerivAt.sum (u := Finset.univ) (fun i _ => h i)
  simpa only [reciprocalTrace, Finset.mul_sum, Finset.sum_fn] using! hd

omit [DecidableEq ι] [Nonempty ι] in
private lemma reciprocalTrace_cauchy (e : ι → ℝ) {x : ℝ} (hx : x ∈ aboveSpectrum e) :
    reciprocalTrace e 2 x ^ 2 ≤ reciprocalTrace e 1 x * reciprocalTrace e 3 x := by
  let z := fun i => ((x-e i)⁻¹ : ℝ)
  have hz (i : ι) : 0 ≤ z i := (inv_pos.mpr (sub_pos.mpr (hx i))).le
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (fun i => Real.sqrt (z i)) (fun i => z i * Real.sqrt (z i))
  have hmul (i : ι) : Real.sqrt (z i) * (z i * Real.sqrt (z i)) = z i ^ 2 := by
    calc
      _ = z i * (Real.sqrt (z i)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hz i), pow_two]
  simp_rw [hmul, mul_pow, Real.sq_sqrt (hz _)] at h
  have hpow (i : ι) : z i ^ 2 * z i = z i ^ 3 := by ring
  simp_rw [hpow] at h
  simpa only [reciprocalTrace, z, inv_pow, pow_one] using h

/-- Outward motion makes the normalized positive spectrum flatter in trace norm. -/
theorem traceShape_outward_monotone (R : PositiveResolvent ι) :
    MonotoneOn (fun x => traceShape (outwardState R x)) (Ici 0) := by
  let e := (outwardBase R.1 R.2).2.eigenvalues
  let s := Real.sqrt (Fintype.card ι : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have heq (x : ℝ) (hx : 0 ≤ x) :
      traceShape (outwardState R x) = reciprocalTrace e 1 x /
        (Real.sqrt (reciprocalTrace e 2 x) * s) := by
    unfold traceShape
    rw [outwardState_of_nonneg R hx, outward_trace R.2 hx, outward_frobenius R.2 hx]
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
  · exact (continuous_traceShape.comp (continuous_outwardState R)).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    have ha : x ∈ aboveSpectrum e := outwardBase_above R.2 hx.le
    have h2 := reciprocalTrace_pos e 2 ha
    have hr := Real.sqrt_pos.mpr h2
    have h1d := hasDerivAt_reciprocalTrace e ha 1
    have h2d := ((hasDerivAt_reciprocalTrace e ha 2).sqrt h2.ne').mul_const s
    have hd := h1d.div h2d (mul_ne_zero hr.ne' hs.ne')
    have hcongr : (fun y => traceShape (outwardState R y)) =ᶠ[𝓝 x]
        (fun y => reciprocalTrace e 1 y / (Real.sqrt (reciprocalTrace e 2 y) * s)) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact heq y hy.le
    exact (hd.congr_of_eventuallyEq hcongr).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have ha : x ∈ aboveSpectrum e := outwardBase_above R.2 hx.le
    have h2 := reciprocalTrace_pos e 2 ha
    have hr := Real.sqrt_pos.mpr h2
    have hC := reciprocalTrace_cauchy e ha
    norm_num
    apply div_nonneg _ (sq_nonneg _)
    have he : -(reciprocalTrace e 2 x) * (Real.sqrt (reciprocalTrace e 2 x) * s) -
        reciprocalTrace e 1 x * (-(2 : ℝ) * reciprocalTrace e 3 x /
          (2 * Real.sqrt (reciprocalTrace e 2 x)) * s) =
        (reciprocalTrace e 1 x * reciprocalTrace e 3 x - reciprocalTrace e 2 x ^ 2) *
          s / Real.sqrt (reciprocalTrace e 2 x) := by
      field_simp [hr.ne']
      nlinarith only [Real.sq_sqrt h2.le]
    simp only [neg_mul] at he
    rw [he]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hC) hs.le) hr.le

end
end SingularValueBounds.KL
