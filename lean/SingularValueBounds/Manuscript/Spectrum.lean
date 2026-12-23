import SingularValueBounds.Manuscript.Basic

/-! # §2, from strict spectral barriers to singular values -/

open Matrix
noncomputable section
namespace SubGaussian.Manuscript

variable {m n : ℕ}

/-- Partial Gram sum, with the last row at the head of the list. -/
def gram (x : Fin m → Fin n → ℝ) (l : List (Fin m)) :=
  (l.map fun i => vecMulVec (x i) (x i)).sum

theorem gram_cons (x : Fin m → Fin n → ℝ) (i : Fin m) (l : List (Fin m)) :
    gram x (i :: l) = gram x l + vecMulVec (x i) (x i) := by
  simp [gram, add_comm]

/-- H_m = Aᵀ A in the convention used by the root singular values. -/
theorem gram_all (A : Matrix (Fin m) (Fin n) ℝ) :
    gram (fun i => A i) (List.finRange m).reverse = Aᴴ * A := by
  rw [gram, List.map_reverse, List.sum_reverse,
    ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]

/-- The cost b is the initial distance plus accumulated corrections. -/
def gap (upper : Bool) (H : Matrix (Fin n) (Fin n) ℝ) (S b : ℝ) :=
  if upper then (S + b) • (1 : Matrix (Fin n) (Fin n) ℝ) - H
  else H - (S - b) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- A positive definite gap strictly separates every eigenvalue, including zero. -/
theorem strict_separation {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    {upper : Bool} {S b : ℝ} (h : (gap upper H S b).PosDef) {k : ℕ} (hk : k < n) :
    if upper then NLAlib.eigenvalue H k < S + b else S - b < NLAlib.eigenvalue H k := by
  obtain ⟨v, hv, he⟩ := hH.exists_norm_eq_one_and_mulVec_eq
    (k := k) (by simpa using hk)
  have hne : v ≠ 0 := by
    intro hz
    simp [hz] at hv
  have hp := h.dotProduct_mulVec_pos hne
  have hpos := Matrix.dotProduct_star_self_pos_iff.mpr hne
  cases upper <;>
    simp only [gap, Bool.false_eq_true, ↓reduceIte, sub_mulVec, smul_mulVec, one_mulVec,
      he, ← sub_smul, dotProduct_smul, smul_eq_mul] at hp ⊢ <;>
    exact sub_pos.mp (pos_of_mul_pos_left hp hpos.le)

/-- Both indices are in the unpadded spectrum when n is positive. -/
theorem terminal_separation [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    {upper : Bool} {S b : ℝ}
    (h : (gap upper (gram (fun i => A i) (List.finRange m).reverse) S b).PosDef) :
    if upper then NLAlib.singularValues A 0 ^ 2 < S + b
    else S - b < NLAlib.singularValues A (n-1) ^ 2 := by
  rw [gram_all] at h
  rw [NLAlib.singularValues_sq, NLAlib.singularValues_sq]
  have hn := NeZero.pos n
  cases upper
  · exact strict_separation (isHermitian_conjTranspose_mul_self A) h (k := n-1) (by omega)
  · exact strict_separation (isHermitian_conjTranspose_mul_self A) h (k := 0) hn

end SubGaussian.Manuscript
