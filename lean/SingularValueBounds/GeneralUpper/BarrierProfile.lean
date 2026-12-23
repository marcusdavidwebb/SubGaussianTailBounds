import SingularValueBounds.GeneralUpper.BarrierShape

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1200000

def levelMass : ℕ → ℝ
  | 0 => 0.12
  | 1 => 0.16
  | 2 => 0.22
  | 3 => 0.25
  | 4 => 0.32
  | 5 => 0.38
  | 6 => 0.45
  | 7 => 0.51
  | 8 => 0.58
  | 9 => 0.65
  | 10 => 0.70
  | 11 => 0.75
  | 12 => 0.80
  | 13 => 0.85
  | 14 => 0.95
  | _ => 1

def levelCoeff : ℕ → ℝ
  | 0 => 1.67
  | 1 => 1.69
  | 2 => 1.71
  | 3 => 1.72
  | 4 => 1.75
  | 5 => 1.78
  | 6 => 1.81
  | 7 => 1.83
  | 8 => 1.86
  | 9 => 1.90
  | 10 => 1.93
  | 11 => 1.95
  | 12 => 1.98
  | 13 => 2.035
  | 14 => 2.06
  | _ => 2.09

def cutoff : ℕ → ℝ
  | 0 => 0.940
  | 1 => 0.918
  | 2 => 0.885
  | 3 => 0.868
  | 4 => 0.826
  | 5 => 0.789
  | 6 => 0.743
  | 7 => 0.701
  | 8 => 0.650
  | 9 => 0.593
  | 10 => 0.549
  | 11 => 0.501
  | 12 => 0.449
  | 13 => 0.389
  | 14 => 0.225
  | _ => 0

lemma level_table {i : ℕ} (hi : i < 16) : Level (levelMass i) (levelCoeff i) := by
  interval_cases i <;> norm_num [Level, levelMass, levelCoeff]

lemma levelCoeff_monotone : Monotone levelCoeff := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases hj : j < 15
  · interval_cases j <;> norm_num [levelCoeff]
  · have : 15 ≤ j := by omega
    simp only [levelCoeff]
    split <;> try omega
    all_goals split <;> try omega
    exact le_rfl

lemma cutoff_antitone : Antitone cutoff := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases hj : j < 15
  · interval_cases j <;> norm_num [cutoff]
  · have : 15 ≤ j := by omega
    simp only [cutoff]
    split <;> try omega
    all_goals split <;> try omega
    exact le_rfl

lemma cutoff_nonneg (j : ℕ) : 0 ≤ cutoff j := by
  by_cases hj : j < 15
  · interval_cases j <;> norm_num [cutoff]
  · simp only [cutoff]
    split <;> try omega
    exact le_rfl

lemma sqrt_le_cutoff {i : ℕ} (hi : i < 15) :
    Real.sqrt (1 - levelMass i) ≤ cutoff i - 0.001 := by
  interval_cases i <;> rw [Real.sqrt_le_iff] <;> norm_num [levelMass, cutoff]

def increment (j : ℕ) : ℝ := levelCoeff (j+1) - levelCoeff j

lemma increment_nonneg (j : ℕ) : 0 ≤ increment j :=
  sub_nonneg.mpr (levelCoeff_monotone (Nat.le_succ _))

lemma levelCoeff_sum (i : ℕ) :
    levelCoeff 0 + ∑ j ∈ Finset.range i, increment j = levelCoeff i := by
  induction i with
  | zero => simp
  | succ i hi => rw [Finset.sum_range_succ, ← add_assoc, hi, increment]; ring

def ramp (a T : ℝ) : ℝ := min 1 (max 0 ((a-T) / 0.001))

lemma ramp_nonneg (a T : ℝ) : 0 ≤ ramp a T := le_min zero_le_one (le_max_left _ _)
lemma ramp_le_one (a T : ℝ) : ramp a T ≤ 1 := min_le_left _ _
lemma ramp_eq_one {a T : ℝ} (h : T ≤ a - 0.001) : ramp a T = 1 := by
  unfold ramp
  apply min_eq_left
  exact le_trans ((le_div_iff₀ (by norm_num)).mpr (by linarith)) (le_max_right _ _)
lemma ramp_eq_zero {a T : ℝ} (h : a ≤ T) : ramp a T = 0 := by
  unfold ramp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num))]
  norm_num

/-- The row coefficient is a continuous upper bound for the smallest applicable level. -/
def profile (d T : ℝ) : ℝ :=
  levelCoeff 0 + ∑ j ∈ Finset.range 15, increment j * ramp (cutoff j + d) T

lemma profile_continuous (d : ℝ) : Continuous (profile d) := by
  unfold profile ramp
  fun_prop

lemma profile_antitone (d : ℝ) : Antitone (profile d) := by
  intro S T hST
  unfold profile ramp
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left
    (min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right
      (sub_le_sub_left hST _) (by norm_num)))) (increment_nonneg j)

lemma profile_nonneg (d T : ℝ) : 0 ≤ profile d T := by
  unfold profile
  have h : 0 ≤ levelCoeff 0 := by norm_num [levelCoeff]
  exact add_nonneg h (Finset.sum_nonneg fun j _ => mul_nonneg (increment_nonneg j) (ramp_nonneg _ _))

lemma profile_le_top (d T : ℝ) : profile d T ≤ levelCoeff 15 := by
  rw [← levelCoeff_sum 15]
  exact add_le_add_right (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (increment_nonneg j) (ramp_le_one _ _)) _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma profile_level (R : PositiveResolvent ι) :
    ∃ m g : ℝ, Level m g ∧ mass (upperNormalizedSpectrum R.1 R.2) ≤ m ∧
      g ≤ profile (4/Real.sqrt (Fintype.card ι)) (traceShape R) := by
  let M := mass (upperNormalizedSpectrum R.1 R.2)
  let d := 4/Real.sqrt (Fintype.card ι : ℝ)
  have hM : M ≤ 1 := mass_le_one (upperNormalizedSpectrum_properties R.2).2
  have hx : ∃ j, M ≤ levelMass j := ⟨15, by simpa only [levelMass] using hM⟩
  let i := Nat.find hx
  have hi : i ≤ 15 := Nat.find_min' hx (by simpa only [levelMass] using hM)
  refine ⟨levelMass i, levelCoeff i, level_table (by omega), Nat.find_spec hx, ?_⟩
  have hprefix (j : ℕ) (hj : j < i) :
      ramp (cutoff j + d) (traceShape R) = 1 := by
    have hM' : levelMass j < M := lt_of_not_ge (Nat.find_min hx hj)
    have hshape := traceShape_le_mass R
    have hs := (Real.sqrt_le_sqrt (sub_le_sub_left hM'.le 1)).trans
      (sqrt_le_cutoff (show j < 15 by omega))
    apply ramp_eq_one
    linarith only [hshape, hs]
  rw [← levelCoeff_sum i]
  unfold profile
  apply add_le_add_right
  have he : (∑ j ∈ Finset.range i, increment j) =
      ∑ j ∈ Finset.range i, increment j * ramp (cutoff j + d) (traceShape R) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hprefix j (Finset.mem_range.mp hj), mul_one]
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) (fun j _ _ =>
    mul_nonneg (increment_nonneg j) (ramp_nonneg _ _))

end
end SingularValueBounds.KL.GeneralUpper
