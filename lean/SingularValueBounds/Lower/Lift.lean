import SingularValueBounds.Lower.Mass
import SingularValueBounds.LowerEntropy.Expectation
import SingularValueBounds.LowerSupport.ScoreDefs

/-! # Passing from the analytic entropy bounds to integer level tests -/
open Real
namespace SingularValueBounds.Lower.Levels
noncomputable section
set_option maxHeartbeats 1300000

def val (n : ℕ) : ℝ := (n:ℝ)/10000000000
def small (n : ℕ) : ℝ := (n:ℝ)/scale

lemma val_nonneg (n) : 0 ≤ val n := by unfold val; positivity

lemma small_nonneg (n) : 0 ≤ small n := by unfold small; positivity

lemma small_eq (n) : small n = val (10000*n) := by
  unfold small val scale
  push_cast
  ring

/-- An upper bound on the residual after completing the square. -/
def residualOK (w W b₂ R : ℕ) : Bool :=
  decide (4 * W * 10000000000 + b₂ * R ≤ 4 * 100000000000000 * w)

lemma residual_sound {w W b₂ R : ℕ} {ρ : ℝ} (hb : ρ^2 ≤ val b₂)
    (h : residualOK w W b₂ R = true) : val W + ρ^2 * val R / 4 ≤ small w := by
  have h' := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true h)
  push_cast at h'
  have he := mul_le_mul_of_nonneg_right hb (val_nonneg R)
  unfold val small scale at *
  push_cast
  linarith only [h', he]

def capOK (cap g b₂ R : ℕ) : Bool :=
  decide (g ≤ 10000*cap ∧ b₂*R ≤ (10000*cap-g)^2)

lemma cap_sound {cap g b₂ R : ℕ} {ρ : ℝ} (hb : ρ^2 ≤ val b₂)
    (h : capOK cap g b₂ R = true) : val g + ρ*√(val R) ≤ small cap := by
  simp only [capOK, decide_eq_true_eq] at h
  rw [small_eq, ← le_sub_iff_add_le']
  have hpos : 0 ≤ val (10000*cap) - val g := sub_nonneg.mpr
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (by norm_num))
  apply le_of_sq_le_sq _ hpos
  rw [mul_pow, sq_sqrt (val_nonneg _)]
  apply (mul_le_mul_of_nonneg_right hb (val_nonneg R)).trans
  have h' := (Nat.cast_le (α:=ℝ)).mpr h.2
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h.1] at h'
  unfold val
  rw [← sub_div,div_pow,div_mul_div_comm, sq (10000000000:ℝ)]
  rw [Nat.cast_mul]
  exact div_le_div_of_nonneg_right h' (by norm_num)

def Test.Holds (x e : ℝ) (w : ℕ) (t : Test) :=
  t.g < e → (e-t.g)*(x+t.h-scale) ≤ w*(scale:ℝ)

lemma lift {s L e a d : ℝ} {w : ℕ} {t : Test} (hL : 0 < L)
    (hg : a ≤ small t.g) (hh : small t.h ≤ 1 + d)
    (h : a < e → (e-a)*(s/L + d - 1/L) ≤ small w) :
    t.Holds (coord L s) (scale * e) w := by
  intro hcond
  have hp := scale_pos
  have hlt : small t.g < e := (div_lt_iff₀' hp).mpr hcond
  have h₁ := h (hg.trans_lt hlt)
  have hb : (e - small t.g) * ((s-1)/L + small t.h - 1) ≤ small w := by
    by_cases hneg : (s-1)/L + small t.h - 1 ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlt.le) hneg).trans (small_nonneg w)
    · have he : (s-1)/L + small t.h - 1 ≤ s/L + d - 1/L := by
        rw [sub_div]; linarith only [hh]
      exact (mul_le_mul (sub_le_sub_left hg _) he (le_of_not_ge hneg)
        (sub_nonneg.mpr (hg.trans hlt.le))).trans h₁
  unfold small at hb
  have hx := mul_le_mul_of_nonneg_left hb (sq_nonneg (scale:ℝ))
  unfold coord
  convert! hx using 1 <;> field_simp

theorem lift_pair {s L e g ρ η : ℝ} {R W b₂ w : ℕ} {full part : Test}
    (hL : 0 < L) (hb : ρ^2 ≤ val b₂) (hw : residualOK w W b₂ R = true)
    (hf : g ≤ small full.g) (hf' : small full.h ≤ 1+g+1/L-η)
    (hp : g+0.071*η ≤ small part.g) (hp' : small part.h ≤ 1+g+1/L-0.6*η)
    (h : LowerEntropy.Bound e s L g ρ (val R) (val W) η) :
    full.Holds (coord L s) (scale*e) w ∧ part.Holds (coord L s) (scale*e) w := by
  have hr := residual_sound hb hw
  constructor
  · apply lift (d:=g+1/L-η) hL hf (by linarith only [hf'])
    intro hg
    convert! (h.full hg).trans hr using 1
    ring
  · apply lift (d:=g+1/L-0.6*η) hL hp (by linarith only [hp'])
    intro hg
    convert! (h.partialFloor hg).trans hr using 1
    ring

end
end SingularValueBounds.Lower.Levels
