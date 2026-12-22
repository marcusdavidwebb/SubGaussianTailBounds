import SingularValueBounds.LowerSupport.Log

/-! Soundness of the two floor parameters on a strip, including its endpoints. -/
namespace SingularValueBounds.LowerSupport
open Lower.Levels (Test)

lemma scaled_cast (n : ℕ) : scaled n = (n:ℝ)/10^10 := by unfold scaled; norm_num
lemma unit_cast : (unit:ℝ) = 10000000000 := by norm_num [unit]
lemma scaled_pos {n : ℕ} (hn : 0 < n) : 0 < scaled n := by unfold scaled; positivity

lemma between_affine {a b x c d e : ℝ} (hx : a ≤ x) (hy : x ≤ b)
    (h₀ : c+d*a ≤ e) (h₁ : c+d*b ≤ e) : c+d*x ≤ e := by
  rcases le_total 0 d with h|h
  · linarith only [h₁,mul_le_mul_of_nonneg_left hy h]
  · linarith only [h₀,mul_le_mul_of_nonpos_left hx h]

variable {r : Support} {uLo uHi g : ℕ} {f p : Test}

private lemma floor_at {u : ℕ} (hθ : 0 < r.θ) (h : floorsAt r g f p u = true) :
    smallVal f.h + (entropyOrder r/scaled r.θ-1)*scaled u ≤ 1+scaled g ∧
    smallVal p.h + (0.6*entropyOrder r/scaled r.θ-1)*scaled u ≤ 1+scaled g := by
  simp only [floorsAt,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h₀,h₁⟩ := h
  have a := Nat.cast_le (α:=ℝ) |>.mpr h₀
  have b := Nat.cast_le (α:=ℝ) |>.mpr h₁
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,unit_cast,boxUnit] at a b
  unfold smallVal scaled Lower.Levels.scale
  norm_num
  constructor <;> field_simp <;> linarith only [a,b]

theorem floor_sound (hc : floorCheck r uLo uHi g f p = true)
    {L : ℝ} (_hL : 0 < L) (hlo : scaled uLo ≤ 1/L) (hhi : 1/L ≤ scaled uHi) :
    let η := (entropyOrder r:ℝ)/(scaled r.θ*L)
    scaled g ≤ smallVal f.g ∧ smallVal f.h ≤ 1+scaled g+1/L-η ∧
    scaled g+0.071*η ≤ smallVal p.g ∧ smallVal p.h ≤ 1+scaled g+1/L-0.6*η := by
  intro η
  simp only [floorCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hθ,h₀⟩,h₁⟩,ha⟩,hb⟩ := hc
  have hθ' := scaled_pos hθ
  obtain ⟨ha₀,ha₁⟩ := floor_at hθ ha
  obtain ⟨hb₀,hb₁⟩ := floor_at hθ hb
  have h2 := between_affine hlo hhi ha₀ hb₀
  have h3 := between_affine hlo hhi ha₁ hb₁
  have he : η = (entropyOrder r:ℝ)/scaled r.θ*(1/L) := by unfold η; ring
  rw [he]
  refine ⟨?_,?_,?_,?_⟩
  · have a := Nat.cast_le (α:=ℝ) |>.mpr h₀
    norm_num [unit,boxUnit] at a
    norm_num [smallVal,scaled,Lower.Levels.scale]
    linarith only [a]
  · simp only [div_eq_mul_inv] at h2 ⊢
    linarith only [h2]
  · refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hhi (show 0 ≤ (entropyOrder r:ℝ)/scaled r.θ by positivity))
        (by norm_num : (0:ℝ) ≤ 0.071))) ?_
    have a := Nat.cast_le (α:=ℝ) |>.mpr h₁
    norm_num [unit,boxUnit] at a
    norm_num [smallVal,scaled,Lower.Levels.scale]
    field_simp
    linarith only [a]
  · simp only [div_eq_mul_inv] at h3 ⊢
    linarith only [h3]

end SingularValueBounds.LowerSupport
