import SingularValueBounds.UnitLower.SurvivalCells
import SingularValueBounds.UnitLower.Budget

/-!
# A single profile over a rectangle of dimensions and tilts

Above `P` the profile is decreasing. Thus its integral as a function
of the right endpoint is bounded above by the tangent at any `r ≥ P`.
This keeps the dimension comparison affine in the reciprocal dimension.
-/

namespace SubGaussian.UnitLower.Check

open Set MeasureTheory SingularValueBounds.KL

def P : Q := ⟨141422,100000,by decide⟩
def B₀ : Q := ⟨70711,100000,by decide⟩
def S : Q := ⟨315,1000,by decide⟩
def slope₁ : Q := ⟨11,10,by decide⟩

@[simp] lemma val_P : P.val = 1.41422 := by norm_num [P,Q.val]
@[simp] lemma val_B₀ : B₀.val = 0.70711 := by norm_num [B₀,Q.val]
@[simp] lemma val_S : S.val = 0.315 := by norm_num [S,Q.val]
@[simp] lemma val_slope₁ : slope₁.val = 1.1 := by norm_num [slope₁,Q.val]

noncomputable section

def ceiling (T s : ℝ) := min P.val (min (B₀.val + 1.1*T/s) (S.val + 12*T/s))
def height (T L s : ℝ) := max L (min s (ceiling T s))

variable {N T L θ : ℝ}

lemma ceiling_antitone (hT : 0 ≤ T) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ceiling T v ≤ ceiling T u := by
  unfold ceiling
  gcongr

lemma ceiling_nonneg (hT : 0 ≤ T) {s : ℝ} (hs : 0 < s) : 0 ≤ ceiling T s := by
  rw [ceiling, val_P, val_B₀, val_S]
  positivity

lemma height_bounds (hL : L ∈ Icc (0:ℝ) 1) {s : ℝ} (hs : 1 ≤ s) :
    L ≤ height T L s ∧ height T L s ≤ s ∧ height T L s ≤ P.val := by
  exact ⟨le_max_left _ _, max_le (hL.2.trans hs) (min_le_left _ _),
    max_le (hL.2.trans (by rw [val_P]; norm_num)) ((min_le_right _ _).trans (min_le_left _ _))⟩

lemma dominates (hθ : θ ≤ T) {s : ℝ} (hs : 1 ≤ s) :
    envelope θ s ≤ height T L s := by
  have hs' := zero_lt_one.trans_le hs
  have hb : halfRoot ≤ B₀.val := by
    rw [val_B₀]
    exact le_of_sq_le_sq (by rw [halfRoot_sq]; norm_num) (by norm_num)
  refine le_trans ?_ (le_max_right _ _)
  rw [envelope, min_assoc]
  exact min_le_min le_rfl (min_le_min (by rw [val_P]; linarith only [hb, val_B₀])
    (min_le_min (add_le_add hb (by gcongr)) (by rw [val_S]; gcongr)))

def profile (N T L : ℝ) (hT : 0 ≤ T) (hL : L ∈ Icc (0:ℝ) 1) : LowerProfile N where
  height := height T L
  continuous := by
    have hn : ∀ s ∈ Icc (1:ℝ) N, id s ≠ 0 := fun _ h => (zero_lt_one.trans_le h.1).ne'
    exact continuousOn_const.sup (continuousOn_id.inf (continuousOn_const.inf
      ((continuousOn_const.add (continuousOn_const.div continuousOn_id hn)).inf
        (continuousOn_const.add (continuousOn_const.div continuousOn_id hn)))))
  nonneg := fun _ h => hL.1.trans (height_bounds hL h.1).1
  ratio := by
    intro s hs t ht hst
    have hs' := zero_lt_one.trans_le hs.1
    have ht' := zero_lt_one.trans_le ht.1
    dsimp only [height]
    rw [← max_div_div_right hs'.le, ← max_div_div_right ht'.le,
      ← min_div_div_right hs'.le, ← min_div_div_right ht'.le,
      div_self hs'.ne', div_self ht'.ne']
    exact max_le_max (div_le_div_of_nonneg_left hL.1 hs' hst)
      (min_le_min le_rfl (div_le_div₀ (ceiling_nonneg hT hs')
        (ceiling_antitone hT hs' hst) hs' hst))

lemma height_integrable (hT : 0 ≤ T) (hL : L ∈ Icc (0:ℝ) 1)
    {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (height T L) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huv]
  exact (profile v T L hT hL).continuous.mono (Icc_subset_Icc hu le_rfl)

private lemma decreasing (hT : 0 ≤ T) {u v : ℝ} (hu : P.val ≤ u) (huv : u ≤ v) :
    height T L v ≤ height T L u := by
  have hp : 0 < u := by rw [val_P] at hu; linarith
  have h : ceiling T u ≤ P.val := min_le_left _ _
  unfold height
  rw [min_eq_right (h.trans hu)]
  exact max_le_max le_rfl ((min_le_right _ _).trans (ceiling_antitone hT hp huv))

/-- Upper tangent to the integrated cost, valid on either side of the pivot. -/
lemma tangent (hT : 0 ≤ T) (hL : L ∈ Icc (0:ℝ) 1)
    {r : ℝ} (hr : P.val ≤ r) (hN : P.val ≤ N) :
    (∫ s in (1:ℝ)..N, height T L s) ≤
      (∫ s in (1:ℝ)..r, height T L s) + (N-r)*height T L r := by
  have hp : 1 ≤ P.val := by rw [val_P]; norm_num
  have hr' := hp.trans hr
  have hn := hp.trans hN
  rcases le_total r N with h | h
  · have hi := height_integrable hT hL hr' h
    rw [← intervalIntegral.integral_add_adjacent_intervals (height_integrable hT hL le_rfl hr') hi]
    refine add_le_add le_rfl ?_
    have he := intervalIntegral.integral_mono_on h hi
      (intervalIntegrable_const (c := height T L r)) (fun s hs => decreasing hT hr hs.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using he
  · have hi := height_integrable hT hL hn h
    rw [← intervalIntegral.integral_add_adjacent_intervals (height_integrable hT hL le_rfl hn) hi]
    have he := intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (c := height T L r)) hi (fun s hs => decreasing hT (hN.trans hs.1) hs.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at he
    linarith only [he]

lemma initial_area (hT : 0 ≤ T) (hL : L ∈ Icc (0:ℝ) 1) :
    (∫ s in (1:ℝ)..P.val, height T L s) ≤ (P.val^2-1)/2 := by
  have hp : 1 ≤ P.val := by rw [val_P]; norm_num
  have hi := height_integrable hT hL le_rfl hp
  have he := intervalIntegral.integral_mono_on hp hi (continuous_id.intervalIntegrable _ _)
    (fun _ hs => (height_bounds hL hs.1).2.1)
  simpa using he

end
end SubGaussian.UnitLower.Check
