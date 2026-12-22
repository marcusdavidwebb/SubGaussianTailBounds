import SingularValueBounds.Lower.LevelTree
import SingularValueBounds.Lower.Budget

/-! # Continuous trace profiles from verified level bounds -/
open Set MeasureTheory
namespace SingularValueBounds.Lower.Levels
noncomputable section
set_option maxHeartbeats 1200000

def width (N L : ℝ) (l : Line) :=
  (l.a*(N-1) + L*(l.b+10:ℝ)) / scale

def ramp (N L : ℝ) (l : Line) (s : ℝ) :=
  min 1 (max 0 ((1 + width N L l - s) * scale / (10*L)))

lemma ramp_continuous (N L : ℝ) (l : Line) : Continuous (ramp N L l) := by
  unfold ramp
  fun_prop

lemma ramp_nonneg (N L : ℝ) (l : Line) (s : ℝ) : 0 ≤ ramp N L l s :=
  le_min zero_le_one (le_max_left _ _)

lemma ramp_anti (N : ℝ) {L : ℝ} (hL : 0 < L) (l : Line) : Antitone (ramp N L l) := by
  intro x y h
  unfold ramp
  gcongr

def coord (L s : ℝ) := (scale:ℝ)*(s-1)/L

lemma ramp_one {N L s : ℝ} (hL : 0 < L) (l : Line)
    (h : scale*coord L s ≤ l.a*coord L N + l.b*(scale:ℝ)) : 1 ≤ ramp N L l s := by
  have hs := scale_pos
  unfold ramp
  apply le_min le_rfl
  apply le_max_of_le_right
  rw [le_div_iff₀ (by positivity)]
  unfold coord at h
  field_simp at h
  unfold width
  rw [sub_mul, add_mul, div_mul_cancel₀ _ hs.ne']
  linarith only [h]

lemma ramp_integral {N L : ℝ} (hN : 1 ≤ N) (hL : 0 < L) (l : Line) :
    (∫ s in (1:ℝ)..N, ramp N L l s) ≤ width N L l := by
  have hs := scale_pos
  have hw : 0 ≤ width N L l := by unfold width; have := sub_nonneg.mpr hN; positivity
  let b := min N (1 + width N L l)
  have hb : b ∈ Icc 1 N := ⟨le_min hN (le_add_of_nonneg_right hw), min_le_left _ _⟩
  have hi : IntervalIntegrable (ramp N L l) volume 1 N := (ramp_continuous _ _ _).intervalIntegrable _ _
  have hi' : IntervalIntegrable (Set.indicator {x | x ≤ b} (fun _ => (1:ℝ))) volume 1 N := by
    apply (show Antitone (Set.indicator {x | x ≤ b} (fun _ => (1:ℝ))) from ?_).intervalIntegrable
    intro x y hxy
    by_cases h : y ≤ b
    · simp [Set.indicator, h, hxy.trans h]
    · simp [Set.indicator, h]; split <;> norm_num
  calc
    _ ≤ ∫ s in (1:ℝ)..N, Set.indicator {x | x ≤ b} (fun _ => (1:ℝ)) s := by
      apply intervalIntegral.integral_mono_on hN hi hi'
      intro s h
      by_cases hh : s ≤ b
      · rw [Set.indicator_of_mem (show s ∈ {x | x ≤ b} from hh)]
        exact min_le_left _ _
      · have hy : 1 + width N L l < s := lt_of_not_ge fun hh' => hh (le_min h.2 hh')
        rw [Set.indicator_of_notMem (show s ∉ {x | x ≤ b} from hh)]
        exact (min_le_right _ _).trans (max_le le_rfl
          (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) hs.le) (by positivity)))
    _ ≤ _ := by
      rw [intervalIntegral.integral_indicator hb, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      linarith only [show b ≤ 1 + width N L l from min_le_right _ _]

def total (N L : ℝ) (ls : List Line) (s : ℝ) :=
  (ls.map (fun l => ramp N L l s)).sum

lemma total_cons (N L : ℝ) (l : Line) (ls : List Line) :
    total N L (l::ls) = fun s => ramp N L l s + total N L ls s := by
  funext s
  simp only [total, List.map_cons, List.sum_cons]

lemma total_continuous (N L : ℝ) (ls : List Line) : Continuous (total N L ls) := by
  induction ls with
  | nil => exact continuous_const (y := (0:ℝ))
  | cons l ls ih => rw [total_cons]; exact (ramp_continuous _ _ _).add ih

lemma total_anti (N : ℝ) {L : ℝ} (hL : 0 < L) (ls : List Line) : Antitone (total N L ls) := by
  induction ls with
  | nil => exact fun _ _ _ => le_rfl
  | cons l ls ih =>
    rw [total_cons]
    exact fun _ _ h => add_le_add (ramp_anti N hL l h) (ih h)

lemma total_nonneg (N L : ℝ) (ls : List Line) (s : ℝ) : 0 ≤ total N L ls s := by
  induction ls with
  | nil => simp [total]
  | cons l ls ih => rw [total_cons]; exact add_nonneg (ramp_nonneg _ _ _ _) ih

theorem total_integral {N L : ℝ} (hN : 1 ≤ N) (hL : 0 < L) (ls : List Line) :
    (∫ s in (1:ℝ)..N, total N L ls s) ≤
      (((ls.map Line.a).sum:ℝ)*(N-1) + L*((ls.map (fun l => (l.b + 10 : ℕ))).sum:ℝ))/scale := by
  induction ls with
  | nil => simp [total]
  | cons l ls ih =>
    rw [total_cons, intervalIntegral.integral_add
      ((ramp_continuous _ _ _).intervalIntegrable _ _) ((total_continuous _ _ _).intervalIntegrable _ _)]
    apply (add_le_add (ramp_integral hN hL l) ih).trans_eq
    simp only [width, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_ofNat]
    ring

end
end SingularValueBounds.Lower.Levels
