import SingularValueBounds.GeneralUpper.BarrierProfile
import SingularValueBounds.GeneralUpper.BarrierLayers

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1500000

/-- Endpoints of the layers of the decreasing step bound on the continuous profile. -/
def endpoint (d : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else if i ≤ 15 then min 1 (cutoff (i-1) + d) else 0

lemma endpoint_zero (d : ℝ) : endpoint d 0 = 1 := by simp [endpoint]
lemma endpoint_sixteen (d : ℝ) : endpoint d 16 = 0 := by norm_num [endpoint]

lemma endpoint_nonneg {d : ℝ} (hd : 0 ≤ d) (i : ℕ) : 0 ≤ endpoint d i := by
  unfold endpoint
  split
  · norm_num
  · split
    · exact le_min zero_le_one (add_nonneg (cutoff_nonneg _) hd)
    · exact le_rfl

lemma endpoint_le_one (d : ℝ) (i : ℕ) : endpoint d i ≤ 1 := by
  unfold endpoint
  split
  · exact le_rfl
  · split
    · exact min_le_left _ _
    · norm_num

lemma endpoint_antitone {d : ℝ} (hd : 0 ≤ d) : Antitone (endpoint d) := by
  apply antitone_nat_of_succ_le
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [endpoint_zero]
    exact endpoint_le_one _ _
  · by_cases hi' : i+1 ≤ 15
    · have hcut := cutoff_antitone (show i-1 ≤ i+1-1 by omega)
      simp only [endpoint, if_neg (show i+1 ≠ 0 by omega), if_neg hi.ne',
        if_pos hi', if_pos (show i ≤ 15 by omega)]
      exact min_le_min_left _ (add_le_add_left hcut _)
    · have he : endpoint d (i+1) = 0 := by
        simp only [endpoint, if_neg (show i+1 ≠ 0 by omega), if_neg hi']
      rw [he]
      exact endpoint_nonneg hd i

lemma profile_le_level {d y : ℝ} {i : ℕ} (hi : i < 16)
    (hy : endpoint d (i+1) < y) (hy1 : y ≤ 1) :
    profile d y ≤ levelCoeff i := by
  by_cases hlast : i = 15
  · subst i
    exact profile_le_top _ _
  have hi' : i ≤ 15 := by omega
  have hy' : min 1 (cutoff i + d) < y := by
    simpa only [endpoint, if_neg (show i+1 ≠ 0 by omega), if_pos (show i+1 ≤ 15 by omega),
      Nat.add_sub_cancel] using hy
  have hd : cutoff i + d ≤ y := by
    by_contra! hc
    exact hy'.not_ge (le_min hy1 hc.le)
  rw [← levelCoeff_sum i]
  unfold profile
  apply add_le_add_right
  let f := fun j => increment j * ramp (cutoff j + d) y
  have hf (j : ℕ) (hj : i ≤ j) : f j = 0 := by
    simp only [f, ramp_eq_zero ((add_le_add_left (cutoff_antitone hj) d).trans hd), mul_zero]
  change (∑ j ∈ Finset.range 15, f j) ≤ ∑ j ∈ Finset.range i, increment j
  have he : (∑ j ∈ Finset.range 15, f j) = ∑ j ∈ Finset.range i, f j := by
    rw [show 15 = i+(15-i) by omega, Finset.sum_range_add]
    have htail : (∑ j ∈ Finset.range (15-i), f (i+j)) = 0 :=
      Finset.sum_eq_zero fun j _ => hf (i+j) (Nat.le_add_right i j)
    rw [htail, add_zero]
  rw [he]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (increment_nonneg j) (ramp_le_one _ _)

def layerSum (d z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 16, (layerRemainder (levelCoeff i) (endpoint d i) z -
    layerRemainder (levelCoeff i) (endpoint d (i+1)) z)

def layerKernel (d z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 16, ((min (endpoint d i) (levelCoeff i/z))^2 -
    (min (endpoint d (i+1)) (levelCoeff i/z))^2)

lemma layerSum_nonneg {d z : ℝ} (hd : 0 ≤ d) (hz : 0 < z) : 0 ≤ layerSum d z :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr
    (layerRemainder_mono_cutoff hz (endpoint_antitone hd (Nat.le_succ i)))

lemma layerSum_hasDerivAt (d : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (layerSum d) (-layerKernel d z) z := by
  have he (i : ℕ) : HasDerivAt
      (fun q => layerRemainder (levelCoeff i) (endpoint d i) q -
        layerRemainder (levelCoeff i) (endpoint d (i+1)) q)
      (-((min (endpoint d i) (levelCoeff i/z))^2 -
        (min (endpoint d (i+1)) (levelCoeff i/z))^2)) z := by
    convert! (layerRemainder_antideriv (g := levelCoeff i) (y := endpoint d i) hz).sub
        (layerRemainder_antideriv (g := levelCoeff i) (y := endpoint d (i+1)) hz) using 1
    ring
  simpa only [layerSum, layerKernel, Finset.sum_neg_distrib, Finset.sum_fn] using!
    HasDerivAt.sum (u := Finset.range 16) (fun i _ => he i)

private lemma sum_range_differences (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (f i - f (i+1))) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m hm => rw [Finset.sum_range_succ, hm]; ring

/-- Infeasibility bounds the squared trace shape by the layer kernel. -/
lemma trace_sq_le_layerKernel {d z T : ℝ} (hd : 0 ≤ d) (hz : 0 < z) (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1) (hbad : z*T < profile d T) : T^2 ≤ layerKernel d z := by
  let f := fun i : ℕ => (min T (endpoint d i))^2
  have he : (∑ i ∈ Finset.range 16, (f i - f (i+1))) = T^2 := by
    rw [sum_range_differences]
    simp only [f, endpoint_zero, endpoint_sixteen, min_eq_left hT1, min_eq_right hT0,
      zero_pow (by decide : 2 ≠ 0), sub_zero]
  rw [← he]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  let a := endpoint d (i+1)
  let b := endpoint d i
  let g := levelCoeff i/z
  have ha : 0 ≤ a := endpoint_nonneg hd _
  have hab : a ≤ b := endpoint_antitone hd (Nat.le_succ i)
  have hg0 : 0 ≤ g := div_nonneg
    ((by norm_num [levelCoeff] : (0 : ℝ) ≤ levelCoeff 0).trans (levelCoeff_monotone (Nat.zero_le i))) hz.le
  have hge : (min a g)^2 ≤ (min b g)^2 :=
    pow_le_pow_left₀ (le_min ha hg0) (min_le_min_right _ hab) _
  change (min T b)^2 - (min T a)^2 ≤ (min b g)^2 - (min a g)^2
  by_cases hTa : T ≤ a
  · rw [min_eq_left hTa, min_eq_left (hTa.trans hab), sub_self]
    exact sub_nonneg.mpr hge
  · rcases hab.eq_or_lt with heq | hab'
    · simp [heq]
    have hmin : min T b ≤ g := by
      by_contra! h
      have hmin' : max a g < min T b :=
        max_lt (lt_min (lt_of_not_ge hTa) hab') h
      let y := (max a g + min T b)/2
      have hy : max a g < y := by dsimp [y]; linarith only [hmin']
      have hay : a < y := (le_max_left a g).trans_lt hy
      have hgy : g < y := (le_max_right a g).trans_lt hy
      have hyt : y ≤ T := (show y ≤ min T b by dsimp [y]; linarith).trans (min_le_left _ _)
      have hpy := profile_le_level hi' hay (hyt.trans hT1)
      have hp := profile_antitone d hyt
      have hzT : levelCoeff i < z*T := by
        have hh := (div_lt_iff₀ hz).mp hgy
        nlinarith only [hh, mul_le_mul_of_nonneg_left hyt hz.le]
      linarith only [hpy, hp, hbad, hzT]
    rw [min_eq_right (le_of_not_ge hTa)]
    have hb' : min T b ≤ min b g := le_min (min_le_right _ _) hmin
    have ha' : (min a g)^2 ≤ a^2 :=
      pow_le_pow_left₀ (le_min ha hg0) (min_le_left _ _) _
    have hb'' : (min T b)^2 ≤ (min b g)^2 :=
      pow_le_pow_left₀ (le_min hT0 (ha.trans hab)) hb' _
    linarith only [ha', hb'']

lemma layerSum_at_base (d : ℝ) :
    layerSum d (levelCoeff 0) =
      2 * (∑ i ∈ Finset.range 16, levelCoeff i * (endpoint d i - endpoint d (i+1))) -
        levelCoeff 0 := by
  have h0 : 0 < levelCoeff 0 := by norm_num [levelCoeff]
  have h (i j : ℕ) : endpoint d j * levelCoeff 0 ≤ levelCoeff i :=
    (mul_le_of_le_one_left h0.le (endpoint_le_one _ _)).trans
      (levelCoeff_monotone (Nat.zero_le i))
  simp only [layerSum, layerRemainder_of_small h0 (h _ _)]
  have he (i : ℕ) : 2*levelCoeff i*endpoint d i-(endpoint d i)^2*levelCoeff 0 -
      (2*levelCoeff i*endpoint d (i+1)-(endpoint d (i+1))^2*levelCoeff 0) =
      2*(levelCoeff i*(endpoint d i-endpoint d (i+1))) -
        levelCoeff 0*((endpoint d i)^2-(endpoint d (i+1))^2) := by ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_range_differences,
    endpoint_zero, endpoint_sixteen]
  ring

lemma layer_cost_le (d : ℝ) :
    (∑ i ∈ Finset.range 16, levelCoeff i * (endpoint d i - endpoint d (i+1))) ≤
      1.938 + 0.42*d := by
  have he : (∑ i ∈ Finset.range 16, levelCoeff i * (endpoint d i - endpoint d (i+1))) =
      levelCoeff 0 + ∑ j ∈ Finset.range 15, increment j * endpoint d (j+1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, increment, endpoint_zero,
]
    ring_nf
    simp [endpoint_sixteen]
  rw [he]
  have hf : (∑ j ∈ Finset.range 15, increment j * endpoint d (j+1)) ≤
      ∑ j ∈ Finset.range 15, increment j * (cutoff j+d) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply mul_le_mul_of_nonneg_left _ (increment_nonneg j)
    simpa only [endpoint, if_neg (show j+1 ≠ 0 by omega), if_pos (show j+1 ≤ 15 by omega),
      Nat.add_sub_cancel] using min_le_right 1 (cutoff j+d)
  apply le_trans (add_le_add_right hf _)
  norm_num [Finset.sum_range_succ, increment, cutoff, levelCoeff]
  linarith

end
end SingularValueBounds.KL.GeneralUpper
