import SingularValueBounds.UnitLower.MiddleProfile

/-! # Checking an upper integral for the profile -/

namespace SubGaussian.UnitLower.Check

open Q Set MeasureTheory

inductive Line
  | cap
  | short
  | long

def Line.intercept : Line → Q
  | .cap => P
  | .short => B₀
  | .long => S

def Line.coeff (T : Q) : Line → Q
  | .cap => 0
  | .short => slope₁*T
  | .long => 12*T

lemma Line.bound (d : Line) (T : Q) (s : ℝ) :
    ceiling T.val s ≤ d.intercept.val + (d.coeff T).val/s := by
  cases d with
  | cap => simpa only [intercept, coeff, val0, zero_div, add_zero] using
      (show ceiling T.val s ≤ P.val from min_le_left _ _)
  | short =>
    simp only [intercept, coeff, val_mul, val_slope₁]
    exact (min_le_right _ _).trans (min_le_left _ _)
  | long =>
    simp only [intercept, coeff, val_mul, val12]
    exact (min_le_right _ _).trans (min_le_right _ _)

lemma Line.nonneg (d : Line) {T : Q} (hT : 0 ≤ T.val) : 0 ≤ (d.coeff T).val := by
  cases d <;> simp only [coeff, val_mul, val_slope₁, val12, val0] <;> positivity

/-- The chosen line bounds the unfloored profile on the entire interval.
`flat` specifies which side of its intersection with L to use. -/
structure Piece where
  stop : Q
  line : Line
  flat : Bool
  logBound : Q

def Piece.test (T L u : Q) (p : Piece) : Bool :=
  let a := p.line.intercept
  let b := p.line.coeff T
  le u p.stop && if p.flat then le (a+b/u) L else
    le L (a+b/p.stop) && logCheck (p.stop/u) p.logBound

def Piece.area (T L u : Q) (p : Piece) : Q :=
  if p.flat then L*(p.stop-u)
  else p.line.intercept*(p.stop-u) + p.line.coeff T*p.logBound

lemma Piece.sound {T L u : Q} (hT : 0 ≤ T.val) (hL : L.val ∈ Icc (0:ℝ) 1)
    (hu : 1 ≤ u.val) (p : Piece) (h : test T L u p) :
    u.val ≤ p.stop.val ∧ (∫ s in u.val..p.stop.val, height T.val L.val s) ≤
      (area T L u p).val := by
  rw [test, Bool.and_eq_true, le_spec] at h
  obtain ⟨hv, h⟩ := h
  have hi := height_integrable hT hL hu hv
  have h₀ := zero_lt_one.trans_le hu
  have h₁ := h₀.trans_le hv
  let a := p.line.intercept.val
  let b := (p.line.coeff T).val
  have hb : 0 ≤ b := p.line.nonneg hT
  have he (s : ℝ) : height T.val L.val s ≤ max L.val (a+b/s) :=
    max_le_max le_rfl ((min_le_right _ _).trans (p.line.bound T s))
  refine ⟨hv, ?_⟩
  by_cases hf : p.flat
  · rw [if_pos hf, le_spec, val_add, val_div] at h
    have hh := intervalIntegral.integral_mono_on hv hi
      (intervalIntegrable_const (c := L.val)) fun s hs => (he s).trans (max_le le_rfl
        ((add_le_add le_rfl (div_le_div_of_nonneg_left hb h₀ hs.1)).trans h))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hh
    rw [area, if_pos hf, val_mul, val_sub]
    exact hh
  rw [if_neg hf, Bool.and_eq_true, le_spec, val_add, val_div] at h
  have hl := logCheck_sound (by rw [val_div]; exact div_pos h₁ h₀) h.2
  rw [val_div] at hl
  have hi' : IntervalIntegrable (fun s => b/s) volume u.val p.stop.val := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hv]
    exact continuousOn_const.div continuousOn_id (fun _ hs => (h₀.trans_le hs.1).ne')
  have hh := intervalIntegral.integral_mono_on hv hi
    (intervalIntegrable_const (c := a) |>.add hi') fun s hs =>
    (he s).trans (max_le (h.1.trans
      (add_le_add le_rfl (div_le_div_of_nonneg_left hb (h₀.trans_le hs.1) hs.2))) le_rfl)
  change _ ≤ (∫ s in u.val..p.stop.val, a+b/s) at hh
  rw [intervalIntegral.integral_add intervalIntegrable_const hi',
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (p.stop.val-u.val)] at hh
  have heq : (∫ s in u.val..p.stop.val, b/s) = b*Real.log (p.stop.val/u.val) := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h₀ h₁, div_eq_mul_inv]
  rw [heq] at hh
  rw [area, if_neg hf, val_add, val_mul, val_mul, val_sub]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hb))

def areaTest (T L r u : Q) : List Piece → Bool
  | [] => le r u && le u r
  | p :: ps => p.test T L u && areaTest T L r p.stop ps

def area (T L u : Q) : List Piece → Q
  | [] => 0
  | p :: ps => p.area T L u + area T L p.stop ps

lemma area_sound {T L r u : Q} (hT : 0 ≤ T.val) (hL : L.val ∈ Icc (0:ℝ) 1)
    (hu : 1 ≤ u.val) (ps : List Piece) (h : areaTest T L r u ps) :
    u.val ≤ r.val ∧ (∫ s in u.val..r.val, height T.val L.val s) ≤ (area T L u ps).val := by
  induction ps generalizing u with
  | nil =>
    simp only [areaTest, Bool.and_eq_true, le_spec] at h
    rw [le_antisymm h.1 h.2]
    simp [area]
  | cons p ps ih =>
    rw [areaTest, Bool.and_eq_true] at h
    obtain ⟨hv,hp⟩ := p.sound hT hL hu h.1
    obtain ⟨hr,hs⟩ := ih (hu.trans hv) h.2
    refine ⟨hv.trans hr, ?_⟩
    rw [area, val_add, ← intervalIntegral.integral_add_adjacent_intervals
      (height_integrable hT hL hu hv) (height_integrable hT hL (hu.trans hv) hr)]
    exact add_le_add hp hs

def pivot (B : Box) := 2/(B.a+B.b)
def pivotHeight (T L r : Q) := big L (small r
  (small P (small (B₀+slope₁*T/r) (S+12*T/r))))

def costTest (B : Box) (L C : Q) (ps : List Piece) : Bool :=
  let r := pivot B
  let k := pivotHeight B.T L r
  let slope := (P^2-1)/2 + area B.T L P ps - r*k - (1+α^2)/2
  areaTest B.T L r P ps && le (k-α+B.a*slope) C && le (k-α+B.b*slope) C

lemma cost_sound {B : Box} {ν θ : ℝ} (hB : InBox B ν θ) {L C : Q}
    (hL : L.val ∈ Icc (0:ℝ) 1) {ps : List Piece} (h : costTest B L C ps)
    {N : ℝ} (hn : ν*N = 1) :
    ν*((∫ s in (1:ℝ)..N, height B.T.val L.val s) - (1+0.42^2)/2) - 0.42 ≤ C.val := by
  let r := pivot B
  let k := pivotHeight B.T L r
  let A := (P.val^2-1)/2+(area B.T L P ps).val
  have hN : P.val ≤ N := by
    rw [val_P]
    apply le_of_mul_le_mul_left _ hB.ν_pos
    linarith only [hn, hB.ν_le]
  have ht := hB.T_pos.le
  simp only [costTest, Bool.and_eq_true, le_spec, val_add, val_sub, val_mul, val_pow,
    val_div, val1, val2, alpha_val] at h
  obtain ⟨⟨ha,hlo⟩,hhi⟩ := h
  obtain ⟨hr,hi⟩ := area_sound ht hL (by rw [val_P]; norm_num : 1 ≤ P.val) ps ha
  have hi' : (∫ s in (1:ℝ)..r.val, height B.T.val L.val s) ≤ A := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (height_integrable ht hL le_rfl (by rw [val_P]; norm_num : 1 ≤ P.val))
      (height_integrable ht hL (by rw [val_P]; norm_num) hr)]
    exact add_le_add (initial_area ht hL) hi
  have hk : height B.T.val L.val r.val = k.val := by
    simp only [k, pivotHeight, big_spec, small_spec, val_add, val_mul, val_div, val_slope₁,
      val12, height, ceiling]
  have htan := tangent ht hL hr hN
  change (∫ s in (1:ℝ)..N, height B.T.val L.val s) ≤
    (∫ s in (1:ℝ)..r.val, height B.T.val L.val s) + (N-r.val)*height B.T.val L.val r.val at htan
  rw [hk] at htan
  let d := A-r.val*k.val-(1+0.42^2)/2
  have he : k.val-0.42+ν*d ≤ C.val := by
    rcases le_total 0 d with hd | hd
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB.high hd)).trans hhi
    · exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right hB.low hd)).trans hlo
  unfold d at he
  linarith only [he, mul_le_mul_of_nonneg_left htan hB.ν_pos.le,
    mul_le_mul_of_nonneg_left hi' hB.ν_pos.le, congrArg (fun t => t*k.val) hn]

end SubGaussian.UnitLower.Check
