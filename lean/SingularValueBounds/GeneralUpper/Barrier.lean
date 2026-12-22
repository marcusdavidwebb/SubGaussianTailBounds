import SingularValueBounds.GeneralUpper.BarrierBudget
import SingularValueBounds.GeneralUpper.BarrierCap
import SingularValueBounds.GeneralUpper.BarrierTransfer

open Set Filter
open scoped BigOperators Topology

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1500000

/-- Trace coordinate along the outward corrections for the unscaled matrix process. -/
def traceCoordinate (K b s τ : ℝ) : ℝ :=
  b*s/(K^2*logParameter K*τ) - s/logParameter K

def tracePotential (K b s τ : ℝ) : ℝ :=
  (K^2*logParameter K*s/b) *
    layerSum (4/s) (max (levelCoeff 0 / 2) (traceCoordinate K b s τ))

lemma continuousOn_traceCoordinate {K : ℝ} (hK : 1 ≤ K) (b s : ℝ) :
    ContinuousOn (traceCoordinate K b s) (Ioi 0) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hL : 0 < logParameter K := zero_lt_one.trans_le (one_le_logParameter hK)
  unfold traceCoordinate
  exact (continuousOn_const.div (by fun_prop) (fun x hx =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hK0.ne') hL.ne') (ne_of_gt (mem_Ioi.mp hx)))).sub
      continuousOn_const

lemma continuousOn_tracePotential {K : ℝ} (hK : 1 ≤ K) (b s : ℝ) :
    ContinuousOn (tracePotential K b s) (Ioi 0) := by
  have h : 0 < levelCoeff 0 / 2 := by norm_num [levelCoeff]
  have hls : ContinuousOn (layerSum (4/s)) (Ioi 0) := fun x hx =>
    (layerSum_hasDerivAt (4/s) hx).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun x => max (levelCoeff 0 / 2) (traceCoordinate K b s x)) (Ioi 0) := by
    intro x hx
    have hconst : ContinuousWithinAt (fun _ : ℝ => levelCoeff 0 / 2) (Ioi 0) x :=
      continuousWithinAt_const
    exact hconst.max (continuousOn_traceCoordinate hK b s x hx)
  unfold tracePotential
  refine continuousOn_const.mul (hls.comp hc ?_)
  intro x _
  exact h.trans_le (le_max_left _ _)

lemma tracePotential_nonneg {K b s τ : ℝ} (hK : 1 ≤ K) (hb : 0 < b) (hs : 0 < s) :
    0 ≤ tracePotential K b s τ := by
  have hL : 0 < logParameter K := zero_lt_one.trans_le (one_le_logParameter hK)
  have h : 0 < levelCoeff 0 / 2 := by norm_num [levelCoeff]
  unfold tracePotential
  exact mul_nonneg (by positivity)
    (layerSum_nonneg (by positivity) (h.trans_le (le_max_left _ _)))

def tracePotentialSlope (K b s τ : ℝ) : ℝ :=
  (s^2/τ^2) * layerKernel (4/s) (traceCoordinate K b s τ)

lemma tracePotential_hasDerivAt {K b s τ : ℝ} (hK : 1 ≤ K) (hb : 0 < b)
    (hτ : 0 < τ) (hz : levelCoeff 0 / 2 < traceCoordinate K b s τ) :
    HasDerivAt (tracePotential K b s) (tracePotentialSlope K b s τ) τ := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hL : 0 < logParameter K := zero_lt_one.trans_le (one_le_logParameter hK)
  let w := K^2*logParameter K
  have hw : 0 < w := by dsimp [w]; positivity
  have hcoord : HasDerivAt (traceCoordinate K b s) (-(b*s)/(w*τ^2)) τ := by
    convert! ((hasDerivAt_const τ (b*s)).div ((hasDerivAt_id τ).const_mul w)
      (mul_ne_zero hw.ne' hτ.ne')).sub_const (s/logParameter K) using 1
    simp only [id_eq, zero_mul, zero_sub, mul_one]
    field_simp [hw.ne', hτ.ne']
  have hz0 : 0 < traceCoordinate K b s τ := (by norm_num [levelCoeff] :
    (0 : ℝ) < levelCoeff 0 / 2).trans hz
  have hder : HasDerivAt (fun x => (w*s/b) * layerSum (4/s) (traceCoordinate K b s x))
      (tracePotentialSlope K b s τ) τ := by
    convert! ((layerSum_hasDerivAt (4/s) hz0).comp τ hcoord).const_mul (w*s/b) using 1
    unfold tracePotentialSlope
    field_simp [hb.ne', hw.ne', hτ.ne']
  apply hder.congr_of_eventuallyEq
  filter_upwards [hcoord.continuousAt.tendsto.eventually (eventually_gt_nhds hz)] with x hx
  simp only [tracePotential, max_eq_right hx.le, w]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma tracePotentialSlope_pays {K b : ℝ} (hK : 1 ≤ K) (Q : PositiveResolvent ι)
    (hz : 0 < traceCoordinate K b (Real.sqrt (Fintype.card ι)) (Matrix.trace Q.1))
    (hbad : b < spectralCost K Q) :
    1 ≤ tracePotentialSlope K b (Real.sqrt (Fintype.card ι)) (Matrix.trace Q.1) *
      (frobenius Q.1)^2 := by
  let τ := Matrix.trace Q.1
  let F := frobenius Q.1
  let s := Real.sqrt (Fintype.card ι : ℝ)
  let z := traceCoordinate K b s τ
  let p := traceShape Q
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hL : 0 < logParameter K := zero_lt_one.trans_le (one_le_logParameter hK)
  have hτ : 0 < τ := trace_pos Q.2
  have hF : 0 < F := frobenius_pos Q.2
  have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have heq : z*p = (b-K^2*τ)/(K^2*logParameter K*F) := by
    unfold z p traceCoordinate traceShape
    change (b*s/(K^2*logParameter K*τ)-s/logParameter K)*(τ/(F*s)) = _
    field_simp [hK0.ne', hL.ne', hτ.ne', hs.ne', hF.ne']
  have hzp : z*p < profile (4/s) p := by
    rw [heq]
    apply (div_lt_iff₀ (by positivity : 0 < K^2*logParameter K*F)).mpr
    unfold spectralCost at hbad
    change b < K^2*τ + K^2*logParameter K*F*profile (4/s) p at hbad
    linarith only [hbad, mul_comm (profile (4/s) p) (K^2*logParameter K*F)]
  have h := trace_sq_le_layerKernel (by positivity : 0 ≤ 4/s) hz
    (traceShape_pos Q).le (traceShape_le_one Q) hzp
  have hc : p^2 * (s^2/τ^2) * F^2 = 1 := by
    change (τ/(F*s))^2 * (s^2/τ^2) * F^2 = 1
    field_simp [hτ.ne', hs.ne', hF.ne']
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ s^2/τ^2)) (sq_nonneg F)
  rw [hc] at hh
  rw [mul_comm (layerKernel (4/s) z) (s^2/τ^2)] at hh
  exact hh

/-- The spectral layer budget gives the deterministic correction rule for every cap b. -/
def upperBarrier {K b : ℝ} (hK : 1 ≤ K) (hb : 0 < b) :
    UpperBarrier ι K b ((K*Real.sqrt (Fintype.card ι) + 1.94*K*logParameter K)^2) := by
  let n := (Fintype.card ι : ℝ)
  let s := Real.sqrt n
  let L := logParameter K
  let w := K^2*L
  let u := (K^2*n + w*s*levelCoeff 0)/b
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < s := Real.sqrt_pos.mpr hn
  have hs2 : s^2 = n := Real.sq_sqrt hn.le
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hL1 : 1 ≤ L := one_le_logParameter hK
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hw : 0 < w := by dsimp [w]; positivity
  have hg : 0 < levelCoeff 0 := by norm_num [levelCoeff]
  have hu : 0 < u := by dsimp [u]; positivity
  let R₀ := scalarResolvent (ι := ι) u hu
  let τ₀ := Matrix.trace R₀.1
  let C := traceCost (ι := ι) hK hb
  have hτ : τ₀ = n/u := scalarResolvent_trace u hu
  have hτp : 0 < τ₀ := trace_pos R₀.2
  have hz₀ : traceCoordinate K b s τ₀ = levelCoeff 0 := by
    rw [hτ]
    change b*s/(w*(n/u)) - s/L = levelCoeff 0
    field_simp [hw.ne', hn.ne', hu.ne', hL.ne']
    dsimp [u, w]
    field_simp [hb.ne']
    linear_combination (L * levelCoeff 0) * hs2
  have hz (τ : ℝ) (hτ0 : 0 < τ) (hτ : τ ≤ τ₀) :
      levelCoeff 0 ≤ traceCoordinate K b s τ := by
    rw [← hz₀]
    change b*s/(w*τ₀)-s/L ≤ b*s/(w*τ)-s/L
    apply sub_le_sub_right
    exact div_le_div_of_nonneg_left (mul_nonneg hb.le hs.le) (mul_pos hw hτ0)
      (mul_le_mul_of_nonneg_left hτ hw.le)
  refine ⟨C.rule, u, hu, traceCost_rowCap hK hb, ?_⟩
  intro x m
  have hcost := C.process_outward_le_potential true R₀ x m (tracePotential K b s)
    (tracePotentialSlope K b s) (continuousOn_tracePotential hK b s)
    (fun _ _ _ => tracePotential_nonneg hK hb hs)
    (fun Q hQ _ => tracePotential_hasDerivAt hK hb (trace_pos Q.2)
      ((by linarith only [hg] : levelCoeff 0 / 2 < levelCoeff 0).trans_le
        (hz _ (trace_pos Q.2) hQ)))
    (fun Q hQ hbad => tracePotentialSlope_pays hK Q (hg.trans_le (hz _ (trace_pos Q.2) hQ)) hbad)
  have hpot : tracePotential K b s τ₀ = (w*s/b)*layerSum (4/s) (levelCoeff 0) := by
    unfold tracePotential
    rw [hz₀, max_eq_right (by linarith only [hg])]
  change u+(C.rule.process true R₀ x m).outward ≤ (K*s + 1.94*K*L)^2/b
  apply le_trans (add_le_add_right hcost _)
  change u + tracePotential K b s τ₀ ≤ _
  rw [hpot, layerSum_at_base]
  let A := ∑ i ∈ Finset.range 16, levelCoeff i * (endpoint (4/s) i - endpoint (4/s) (i+1))
  have hA := layer_cost_le (4/s)
  have hmult := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2*w*s from by positivity)
  have hAs : 2*w*s*A ≤ 2*w*s*1.938 + 2*w*1.68 := by
    change 2*w*s*A ≤ 2*w*s*(1.938 + 0.42*(4/s)) at hmult
    have he : 2*w*s*(1.938 + 0.42*(4/s)) = 2*w*s*1.938 + 2*w*1.68 := by
      field_simp [hs.ne']
      ring
    rwa [he] at hmult
  have hL2 := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ w from hw.le)
  have hsL := mul_nonneg hw.le hs.le
  have hsq : (K*s + 1.94*K*L)^2 = K^2*n + 2*w*s*1.94 + 1.94^2*w*L := by
    dsimp [w]
    linear_combination (K^2) * hs2
  rw [hsq]
  change (K^2*n+w*s*levelCoeff 0)/b + (w*s/b)*(2*A-levelCoeff 0) ≤ _
  field_simp [hb.ne']
  nlinarith only [hAs, hL2, hsL]

end
end SingularValueBounds.KL.GeneralUpper
