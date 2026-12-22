import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! # Integrating the multiplicity gain over the first rows -/
open MeasureTheory
namespace SubGaussian.UnitLower
noncomputable section
set_option maxHeartbeats 900000

/-- A legal fractional improvement for a row with multiplicity at least j. -/
def gainSet (n j : ℕ) (L : ℝ) : Set ℝ :=
  {0} ∪ {r | r ∈ Set.Icc (0:ℝ) 1 ∧ n*r^2 + 4*r + 4/j ≤ L^2*(1-r)^2}

def earlyGain (n j : ℕ) (L : ℝ) := sSup (gainSet n j L)

lemma gain_bound (n j : ℕ) (L : ℝ) : BddAbove (gainSet n j L) := by
  refine ⟨1, fun x hx => ?_⟩
  rcases hx with hx | hx
  · exact (Set.mem_singleton_iff.mp hx).trans_le zero_le_one
  · exact hx.1.2

lemma gain_nonneg (n j : ℕ) (L : ℝ) : 0 ≤ earlyGain n j L :=
  le_csSup (gain_bound n j L) (Or.inl rfl)

theorem gain_spec {n j : ℕ} {L K : ℝ} (hj : 1 ≤ j)
    (hL : L ∈ Set.Icc (0:ℝ) 1) (hK : L ≤ K) (hr : 0 < earlyGain n j L) :
    let r := earlyGain n j L
    2 ≤ j ∧ r < 1 ∧ n*r^2 + 4*r + 4/j ≤ K^2*(1-r)^2 := by
  intro r
  have hc : IsClosed (gainSet n j L) := by
    apply isClosed_singleton.union
    exact isClosed_Icc.inter (isClosed_le
      (show Continuous (fun r : ℝ => n*r^2+4*r+4/j) by fun_prop)
      (show Continuous (fun r : ℝ => L^2*(1-r)^2) by fun_prop))
  have hm : r ∈ gainSet n j L := hc.csSup_mem ⟨0, Or.inl rfl⟩ (gain_bound n j L)
  have h0 : 0 < r := hr
  rcases hm with hz | ⟨⟨_,hr1⟩,he⟩
  · exact (h0.ne' (Set.mem_singleton_iff.mp hz)).elim
  have hright : L^2*(1-r)^2 ≤ 1 := mul_le_one₀
    (pow_le_one₀ hL.1 hL.2) (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
  have hrest : 0 ≤ (n:ℝ)*r^2 := by positivity
  refine ⟨?_, ?_, he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.1 hK 2)
    (sq_nonneg _))⟩
  · by_contra! hh
    have hj1 : j = 1 := by omega
    rw [hj1] at he
    norm_num at he
    linarith
  · apply lt_of_le_of_ne hr1
    intro h
    rw [h] at he
    have hpos : 0 ≤ (4:ℝ)/j := by positivity
    nlinarith only [he, hpos, Nat.cast_nonneg (α := ℝ) n]

/-- Count failures by mapping each one to its distinct positive multiplicity. -/
private lemma count_good (n : ℕ) (u : ℕ → ℝ) {w q : ℝ} (hq : 0 ≤ q)
    (h : ∀ i < n, q ≤ ((n-i:ℕ):ℝ) → w ≤ u i) :
    (n:ℝ)-q ≤ ∑ i ∈ Finset.range n, Set.indicator {x | x ≤ u i} (fun _ => (1:ℝ)) w := by
  classical
  let B := (Finset.range n).filter (fun i => u i < w)
  have hb : B.card ≤ (Finset.Icc 1 ⌊q⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun i => n-i)
    · intro i hi
      obtain ⟨hi, hw⟩ := Finset.mem_filter.mp hi
      have hin := Finset.mem_range.mp hi
      have hr : ((n-i:ℕ):ℝ) < q := lt_of_not_ge fun he => hw.not_ge (h i hin he)
      exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hin, Nat.le_floor hr.le⟩
    · intro i hi j hj heq
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      dsimp only at heq
      omega
  have hb' : (B.card:ℝ) ≤ q := by
    have hbn : B.card ≤ ⌊q⌋₊ := by simpa [Nat.card_Icc] using hb
    exact (Nat.cast_le.mpr hbn).trans (Nat.floor_le hq)
  have he : (∑ i ∈ Finset.range n, Set.indicator {x | x ≤ u i} (fun _ => (1:ℝ)) w)
      + B.card = n := by
    have heq : (B.card:ℝ) = ∑ i ∈ Finset.range n, if u i < w then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp [B]
    rw [heq, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ Finset.range n, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : w ≤ u i <;> simp [Set.indicator, h, not_lt.mpr, lt_iff_not_ge]
      _ = _ := by simp
  linarith only [he,hb']

theorem integrated_count (n : ℕ) (u : ℕ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hu : ∀ i < n, 0 ≤ u i)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 W))
    (h1 : ∀ w ∈ Set.Icc 0 W, g w ≤ 1)
    (h : ∀ w ∈ Set.Icc 0 W, ∀ i < n, n*(1-g w) ≤ ((n-i:ℕ):ℝ) → w ≤ u i) :
    (n:ℝ) * (∫ w in (0:ℝ)..W, g w) ≤ ∑ i ∈ Finset.range n, u i := by
  let f := fun (i : ℕ) => Set.indicator {x | x ≤ min W (u i)} (fun _ => (1:ℝ))
  have hint (i) (_ : i ∈ Finset.range n) : IntervalIntegrable (f i) volume 0 W := by
    exact (show Antitone (f i) from by
      intro x y hxy
      by_cases hy : y ≤ min W (u i)
      · simp only [f, Set.indicator_of_mem (show y ∈ {x | x ≤ min W (u i)} from hy),
          Set.indicator_of_mem (show x ∈ {x | x ≤ min W (u i)} from hxy.trans hy), le_refl]
      · simp only [f, Set.indicator_of_notMem (show y ∉ {x | x ≤ min W (u i)} from hy)]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ w in (0:ℝ)..W, ∑ i ∈ Finset.range n, f i w := by
      have hi : IntervalIntegrable g volume 0 W :=
        ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hW])
      have hfi : IntervalIntegrable (fun w => ∑ i ∈ Finset.range n, f i w) volume 0 W := by
        simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ hint
      apply intervalIntegral.integral_mono_on hW (hi.const_mul _) hfi
      intro w hw
      rw [show (n:ℝ) * g w = n - n*(1-g w) by ring]
      exact count_good n (fun i => min W (u i))
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (h1 w hw)))
        (fun i hi he => le_min hw.2 (h w hw i hi he))
    _ ≤ _ := by
      rw [intervalIntegral.integral_finsetSum hint]
      apply Finset.sum_le_sum
      intro i hi
      have hm : min W (u i) ∈ Set.Icc 0 W :=
        ⟨le_min hW (hu i (Finset.mem_range.mp hi)), min_le_left _ _⟩
      unfold f
      rw [intervalIntegral.integral_indicator hm, intervalIntegral.integral_const]
      simp

def earlyIntegral (η L : ℝ) : ℝ :=
  if 2*η < L then
    let h := Real.sqrt (L^2+4*η^2*(1+L^2))
    (L-2*η)/(1+η*L) - 4*η^2/h *
      Real.log (L*(h+L*(1+2*η^2))/(2*η*(h+η*(2+L^2))))
  else 0

def gainQuadratic (η L w : ℝ) := L^2 * (1-η*w)^2 - 4*η*w - w^2

/-- The gain computed at an upper bound η for 1/√n applies to all rows
whose multiplicity is large enough. -/
theorem gain_of_count {n i : ℕ} {ν η L w : ℝ}
    (hν : 0 < ν) (hn : (n:ℝ)*ν^2 = 1) (hη : ν ≤ η) (hη' : η ≤ 0.45)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (hf : 0 < gainQuadratic η L w) (hi : i < n)
    (hj : (n:ℝ)*(1-(1-4*η^2/gainQuadratic η L w)) ≤ ((n-i:ℕ):ℝ)) :
    w ≤ earlyGain n (n-i) L / ν := by
  have hj0 : 0 < ((n-i:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  have hw0 := hw.1
  have hη0 := hν.trans_le hη
  have h1 : η*w ≤ 1 := (mul_le_of_le_one_right hη0.le hw.2).trans (by linarith)
  have h2 : ν*w ≤ η*w := mul_le_mul_of_nonneg_right hη hw.1
  have hsq := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_sub_left h2 1) 2) (sq_nonneg L)
  rw [sub_sub_cancel, ← mul_div_assoc, div_le_iff₀ hf] at hj
  have hcap : 4 / ((n-i:ℕ):ℝ) ≤ gainQuadratic η L w := by
    rw [div_le_iff₀ hj0, mul_comm (gainQuadratic _ _ _)]
    have hsq' := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hν.le hη 2) (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [hsq',hn,hj]
  apply (le_div_iff₀ hν).mpr
  apply le_csSup (gain_bound n (n-i) L)
  right
  refine ⟨⟨by positivity, by linarith only [h1,h2]⟩, ?_⟩
  unfold gainQuadratic at hcap
  linarith only [hcap,hsq,h2,congrArg (fun t : ℝ => t*w^2) hn]

end
end SubGaussian.UnitLower
