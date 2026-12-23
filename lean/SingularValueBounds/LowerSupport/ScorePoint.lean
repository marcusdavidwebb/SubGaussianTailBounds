import SingularValueBounds.LowerSupport.Floor

/-! Removing the integer scales in the two endpoint checks. -/
open Real
namespace SingularValueBounds.LowerSupport
noncomputable section

def mid (a b : ℕ) := (scaled a + scaled b)/2
def logMid (a b M : ℕ) := scaled (logBound (logIndex (2*M) (a+b)) (2*M) (a+b))
def height (r : Support) (v : ℕ) :=
  (r.bound:ℝ)/10000000000 - scaled (r.w*v/unit)

lemma rounded_height (r : Support) (v : ℕ) :
    (r.bound:ℝ)/10^10-scaled r.w*scaled v ≤ height r v := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_mul_le_self (r.w*v) unit)
  rw [Nat.cast_mul, Nat.cast_mul r.w, unit_cast] at h
  unfold height scaled
  norm_num
  linarith

private lemma split_signed (i : ℤ) :
    (i:ℝ) = (i.toNat:ℝ) - ((-i).toNat:ℝ) := by
  simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (Int.cast (R:=ℝ))
    (show i = (i.toNat:ℤ) - (-i).toNat by omega)

set_option maxHeartbeats 800000 in
lemma score_at {r : Support} {a b M g v u : ℕ} (h : scoreAt r a b v M g u = true) :
    2 + (if r.d = 0 then mid a b else 0) +
      (height r v - 2 + if r.d = 0 then logMid a b M - 1 else 0)*scaled u ≤
      scaled r.θ*scaled g := by
  simp only [scoreAt,decide_eq_true_eq] at h
  unfold height mid logMid scaled
  rw [split_signed r.bound]
  by_cases he : r.d = 0
  · simp only [he,if_true] at h ⊢
    have hh := Nat.cast_le (α:=ℝ) |>.mpr h
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,unit_cast] at hh
    linarith only [hh]
  · simp only [if_neg he] at h ⊢
    have hh := Nat.cast_le (α:=ℝ) |>.mpr h
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero,unit_cast] at hh
    linarith only [hh]

theorem interpolate_score {r : Support} {a b M g v : ℕ} (h : scoreCheck r a b v M g = true)
    {L : ℝ} (hlo : scaled a ≤ 1/L) (hhi : 1/L ≤ scaled b) :
    0 < scaled r.θ ∧
    (r.d = 0 → 0 < mid a b ∧ log (scaled M/mid a b) ≤ logMid a b M) ∧
    2 + (if r.d = 0 then mid a b else 0) +
      (height r v - 2 + if r.d = 0 then logMid a b M - 1 else 0)*(1/L) ≤
      scaled r.θ*scaled g := by
  simp only [scoreCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm,hθ⟩,hh⟩,h₀⟩,h₁⟩ := h
  refine ⟨scaled_pos hθ,?_,between_affine hlo hhi (score_at h₀) (score_at h₁)⟩
  intro hd
  obtain ⟨h0,h1⟩ := hh.resolve_left (not_not.mpr hd)
  have hb : 0 < (a:ℝ)+b := by exact_mod_cast hm
  have ht := log_bound hm h0 h1
  have hid : scaled M/mid a b = ((2*M:ℕ):ℝ)/(a+b:ℕ) := by
    unfold mid scaled
    push_cast
    field_simp
  rw [hid]
  exact ⟨by unfold mid scaled; linarith only [hb],ht⟩

end
end SingularValueBounds.LowerSupport
