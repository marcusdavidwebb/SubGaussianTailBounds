import SingularValueBounds.UnitLower.Arithmetic

/-! # Certifying a displacement interval with one Laguerre ratio -/

namespace SubGaussian.UnitLower.Check

open Q Set

/- A certificate records a ratio and an upper displacement. The lower
displacement is the preceding upper displacement, or the band endpoint. -/
structure Box where
  a : Q
  b : Q
  t : Q
  T : Q

structure InBox (B : Box) (ν θ : ℝ) : Prop where
  lo : 0 < B.a.val
  low : B.a.val ≤ ν
  high : ν ≤ B.b.val
  width : B.b.val ≤ 0.45
  small : 0 < B.t.val
  left : B.t.val ≤ θ
  right : θ ≤ B.T.val
  top : B.T.val ≤ 1

namespace InBox

variable {B : Box} {ν θ : ℝ} (h : InBox B ν θ)
include h

lemma ν_pos : 0 < ν := h.lo.trans_le h.low
lemma θ_pos : 0 < θ := h.small.trans_le h.left
lemma θ_le : θ ≤ 1 := h.right.trans h.top
lemma ν_le : ν ≤ 0.45 := h.high.trans h.width
lemma b_pos : 0 < B.b.val := h.ν_pos.trans_le h.high
lemma T_pos : 0 < B.T.val := h.θ_pos.trans_le h.right

end InBox

def α : Q := ⟨42,100,by decide⟩
def rate : Q := ⟨3986,10000,by decide⟩
def slope : Q := ⟨6314,10000,by decide⟩
def bonus : Q := ⟨4,10,by decide⟩
def cutoff : Q := ⟨81,100,by decide⟩

@[simp] lemma alpha_val : α.val = 0.42 := by norm_num [α,val]
@[simp] lemma rate_val : rate.val = 0.3986 := by norm_num [rate,val]
@[simp] lemma slope_val : slope.val = 0.6314 := by norm_num [slope,val]
@[simp] lemma bonus_val : bonus.val = 0.4 := by norm_num [bonus,val]
@[simp] lemma cutoff_val : cutoff.val = 0.81 := by norm_num [cutoff,val]

noncomputable def ratio (ν θ z : ℝ) := θ/(1+ν*(0.42+θ*z))

/-- Scalar premises of the lower determinant bound. -/
def Survives (ν θ z : ℝ) : Prop :=
  let t := ν*(0.42+z)
  let β := ratio ν θ z
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ β ≤ r ∧
    1+r^2 ≤ r*(2*(1+t)-β*(2*t+t^2)+ν^2*(r-β)) ∧
    (0.6314*z ≤ 1-r^2 ∨
      (ν ≤ 1/8 ∧ 0.81 ≤ r^2 ∧ 5*ν^2 ≤ 1-r^2 ∧ 0.6314*z ≤ 1-r^2+0.4*ν^2))

def detTest (B : Box) (z Z r : Q) : Bool :=
  let t := B.a*(α+z)
  let β := B.T/(1+B.a*(α+B.T*z))
  lt 0 r && lt r 1 && le β r &&
    le (1+r^2) (r*(2*(1+t)-β*(2*t+t^2)+B.a^2*(r-β))) &&
    (le (slope*Z) (1-r^2) ||
      (le B.b (1/8) && le cutoff (r^2) && le (5*B.b^2) (1-r^2) &&
        le (slope*Z) (1-r^2+bonus*B.a^2)))

lemma ratio_pos {ν θ z : ℝ} (hν : 0 < ν) (hθ : 0 < θ) (hz : 0 ≤ z) :
    0 < ratio ν θ z := by unfold ratio; positivity

lemma ratio_order {ν θ z a T u : ℝ} (ha : 0 < a) (ht : 0 < θ) (hu : 0 ≤ u)
    (hν : a ≤ ν) (hθ : θ ≤ T) (hz : u ≤ z) :
    ratio ν θ z ≤ ratio a T u := by
  have hh := ha.trans_le hν
  have hT := ht.trans_le hθ
  have hz' := hu.trans hz
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hθ, mul_le_mul hθ hν ha.le hT.le,
    mul_le_mul_of_nonneg_left (mul_le_mul hν hz hu hh.le) (mul_pos ht hT).le]

lemma ratio_size {ν θ z : ℝ} (hν : 0 < ν) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hz : 0 ≤ z) :
    ratio ν θ z*(1+ν*(0.42+z)) ≤ 1 := by
  unfold ratio
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  linarith only [hθ', mul_le_mul_of_nonneg_left hθ' hν.le]

lemma detTest_sound {B : Box} {ν θ z : ℝ} (hB : InBox B ν θ)
    {u v r : Q} (hu : 0 ≤ u.val) (hz : z ∈ Icc u.val v.val) (h : detTest B u v r) :
    Survives ν θ z := by
  simp only [detTest, Bool.and_eq_true, Bool.or_eq_true, le_spec, lt_spec, val_add,
    val_div, val_mul, val_sub, val_pow, val0, val1, val2, val5, val8, cutoff_val, slope_val,
    bonus_val, alpha_val] at h
  obtain ⟨⟨⟨⟨hr,hr'⟩,hβ⟩,hpoly⟩,hthreshold⟩ := h
  have hβ' := ratio_order hB.lo hB.θ_pos hu hB.low hB.right hz.1
  let a := B.a.val
  let t := ν*(0.42+z)
  let t₀ := a*(0.42+u.val)
  let β := ratio ν θ z
  let β₀ := ratio a B.T.val u.val
  have hβ₀ : β₀ ≤ r.val := hβ
  have ht₀ : 0 ≤ t₀ := mul_nonneg hB.lo.le (by linarith)
  have ht : t₀ ≤ t := mul_le_mul hB.low (by linarith [hz.1]) (by linarith) hB.ν_pos.le
  have hbase : β ≤ r.val := hβ'.trans hβ₀
  refine ⟨r.val,hr,hr',hbase,?_,?_⟩
  · refine hpoly.trans (mul_le_mul_of_nonneg_left ?_ hr.le)
    have hsize : β*(1+t) ≤ 1 := ratio_size hB.ν_pos hB.θ_pos hB.θ_le (hu.trans hz.1)
    have hpos : 0 < β := ratio_pos hB.ν_pos hB.θ_pos (hu.trans hz.1)
    have h₁ : β*(2+t+t₀) ≤ 2 := by
      linarith only [hsize, mul_le_mul_of_nonneg_left ht hpos.le]
    have hb : β ≤ β₀ := hβ'
    have h₂ := mul_le_mul (pow_le_pow_left₀ hB.lo.le hB.low 2)
      (sub_le_sub_left hb r.val) (sub_nonneg.mpr hβ₀) (sq_nonneg ν)
    change 2*(1+t₀)-β₀*(2*t₀+t₀^2)+a^2*(r.val-β₀) ≤
      2*(1+t)-β*(2*t+t^2)+ν^2*(r.val-β)
    linarith only [h₂, mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*t₀+t₀^2 by positivity)]
  · rcases hthreshold with h | ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
    · exact .inl (by linarith only [h,hz.2])
    · exact .inr ⟨hB.high.trans h₁,h₂,
        by linarith only [h₃,pow_le_pow_left₀ hB.ν_pos.le hB.high 2],
        by linarith only [h₄,hz.2,pow_le_pow_left₀ hB.lo.le hB.low 2]⟩

end SubGaussian.UnitLower.Check
