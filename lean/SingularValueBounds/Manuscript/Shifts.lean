import SingularValueBounds.Manuscript.ResolventRoot

/-! # Equations defining the two shifts in §3

We extend both shifts by zero away from the positive definite domain.
-/

open Matrix Filter Topology Unitary

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ}

variable {R B : (SqMat n)} {s t c ε : ℝ}

/-- Inversion reverses the positive semidefinite order. -/
theorem pd_inverse_anti (hR : R.PosDef) (hB : B.PosDef) (h : (B - R).PosSemidef) :
    (R⁻¹ - B⁻¹).PosSemidef := by
  have hp := (hR.posSemidef.mul_mul_conjTranspose_same (R⁻¹ - B⁻¹)).add
    (h.mul_mul_conjTranspose_same B⁻¹)
  rw [conjTranspose_sub, hR.inv.isHermitian.eq, hB.inv.isHermitian.eq, sub_mul,
    nonsing_inv_mul _ (det_unit hR), mul_sub B⁻¹, nonsing_inv_mul _ (det_unit hB)] at hp
  convert hp using 1
  rw [mul_sub, sub_add_cancel, sub_mul, one_mul, Matrix.mul_assoc B⁻¹ R R⁻¹,
    mul_nonsing_inv _ (det_unit hR), mul_one]

theorem row_outer_psd (a : Fin n → ℝ) : (vecMulVec a a).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star a

variable [NeZero n]

def deltaMinus (R : SqMat n) (a : Fin n → ℝ) : ℝ := by
  classical
  exact if R.PosDef then -balance 0 R.trace (R⁻¹ + vecMulVec a a) else 0

def deltaPlus (R : SqMat n) (a : Fin n → ℝ) : ℝ := by
  classical
  exact if R.PosDef then balance 0 R.trace (R⁻¹ - vecMulVec a a) else 0

omit [NeZero n] in
theorem profile_zero (B : SqMat n) (s : ℝ) :
    profile 0 B s = ((B + s • (1 : SqMat n))⁻¹).trace := by
  simp [profile, potential]

theorem deltaMinus_spec (hR : R.PosDef) (a : Fin n → ℝ) :
    0 ≤ deltaMinus R a ∧ (R⁻¹ + vecMulVec a a - deltaMinus R a • (1 : SqMat n)).PosDef ∧
    ((R⁻¹ + vecMulVec a a - deltaMinus R a • (1 : SqMat n))⁻¹).trace = R.trace := by
  let D := R⁻¹ + vecMulVec a a
  have hd : D.PosDef := hR.inv.add_posSemidef (row_outer_psd a)
  obtain ⟨hp, he⟩ := balance_spec (le_refl (0 : ℝ)) hd.isHermitian hR.trace_pos
  have h0 : (D + (0 : ℝ) • (1 : SqMat n)).PosDef := by simpa
  have ht := (pd_inverse_anti hR.inv hd (by simpa [D] using row_outer_psd a)).trace_nonneg
  rw [trace_sub, pd_inv_inv hR] at ht
  rw [deltaMinus, if_pos hR, neg_smul, sub_neg_eq_add, ← profile_zero]
  refine ⟨neg_nonneg.mpr ?_, hp, he⟩
  apply ((profile_strictAnti (le_refl (0 : ℝ)) hd.isHermitian).le_iff_ge h0 hp).mp
  rw [he, profile_zero, zero_smul, add_zero]
  exact sub_nonneg.mp ht

theorem deltaPlus_spec (hR : R.PosDef) (a : Fin n → ℝ) :
    0 ≤ deltaPlus R a ∧ (R⁻¹ - vecMulVec a a + deltaPlus R a • (1 : SqMat n)).PosDef ∧
    ((R⁻¹ - vecMulVec a a + deltaPlus R a • (1 : SqMat n))⁻¹).trace = R.trace := by
  let D := R⁻¹ - vecMulVec a a
  have hd : D.IsHermitian := hR.inv.isHermitian.sub (row_outer_psd a).isHermitian
  obtain ⟨hp, he⟩ := balance_spec (le_refl (0 : ℝ)) hd hR.trace_pos
  rw [deltaPlus, if_pos hR, ← profile_zero]
  refine ⟨?_, hp, he⟩
  by_contra! hn
  have hD : D.PosDef := by
    have h := add_scalar_posDef hp (neg_nonneg.mpr hn.le)
    simpa [D, neg_smul, ← sub_eq_add_neg] using h
  have h0 : (D + (0 : ℝ) • (1 : SqMat n)).PosDef := by simpa
  have ht := (pd_inverse_anti hD hR.inv (by simpa [D] using row_outer_psd a)).trace_nonneg
  rw [trace_sub, pd_inv_inv hR] at ht
  have hlt := profile_strictAnti (le_refl (0 : ℝ)) hd hp h0 hn
  rw [he, profile_zero, zero_smul, add_zero] at hlt
  exact (not_lt.mpr (sub_nonneg.mp ht)) hlt

theorem deltaMinus_unique (hR : R.PosDef) (a : Fin n → ℝ)
    (hp : (R⁻¹ + vecMulVec a a - s • (1 : SqMat n)).PosDef)
    (he : ((R⁻¹ + vecMulVec a a - s • (1 : SqMat n))⁻¹).trace = R.trace) :
    s = deltaMinus R a := by
  obtain ⟨_, hp', he'⟩ := deltaMinus_spec hR a
  have ha := profile_strictAnti (le_refl (0 : ℝ))
    (hR.inv.isHermitian.add (row_outer_psd a).isHermitian)
  apply neg_injective
  apply ha.injOn
  · simpa [neg_smul, ← sub_eq_add_neg] using hp
  · simpa [neg_smul, ← sub_eq_add_neg] using hp'
  · simpa [profile_zero, neg_smul, ← sub_eq_add_neg] using he.trans he'.symm

theorem deltaPlus_unique (hR : R.PosDef) (a : Fin n → ℝ)
    (hp : (R⁻¹ - vecMulVec a a + s • (1 : SqMat n)).PosDef)
    (he : ((R⁻¹ - vecMulVec a a + s • (1 : SqMat n))⁻¹).trace = R.trace) :
    s = deltaPlus R a := by
  obtain ⟨_, hp', he'⟩ := deltaPlus_spec hR a
  have ha := profile_strictAnti (le_refl (0 : ℝ))
    (hR.inv.isHermitian.sub (row_outer_psd a).isHermitian)
  exact ha.injOn hp hp' (by rw [profile_zero, profile_zero, he, he'])

/-- Both choices of shift depend continuously on the matrix and row together
on the positive definite domain. -/
theorem continuousOn_shifts :
    ContinuousOn (fun x : SqMat n × (Fin n → ℝ) => deltaMinus x.1 x.2) {x | x.1.PosDef} ∧
    ContinuousOn (fun x : SqMat n × (Fin n → ℝ) => deltaPlus x.1 x.2) {x | x.1.PosDef} := by
  let S := {x : SqMat n × (Fin n → ℝ) | x.1.PosDef}
  suffices ∀ x ∈ S,
      ContinuousWithinAt (fun x => deltaMinus x.1 x.2) S x ∧
      ContinuousWithinAt (fun x => deltaPlus x.1 x.2) S x from
    ⟨fun x hx => (this x hx).1, fun x hx => (this x hx).2⟩
  intro x hx
  have hR : x.1.PosDef := hx
  have hr : Tendsto (fun y => y.1⁻¹) (𝓝[S] x) (𝓝 x.1⁻¹) :=
    (continuousAt_inv_pd hR).tendsto.comp continuous_fst.continuousWithinAt
  have ha : Tendsto (fun y => vecMulVec y.2 y.2) (𝓝[S] x) (𝓝 (vecMulVec x.2 x.2)) :=
    (continuous_snd.matrix_vecMulVec continuous_snd).continuousWithinAt
  have ht : Tendsto (fun y => y.1.trace) (𝓝[S] x) (𝓝 x.1.trace) :=
    continuous_fst.matrix_trace.continuousWithinAt
  have hm : ∀ᶠ y in 𝓝[S] x, y.1⁻¹.IsHermitian := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : y.1.PosDef)
    exact hy.inv.isHermitian
  have hA := (row_outer_psd x.2).isHermitian
  constructor
  · unfold ContinuousWithinAt
    simp only [deltaMinus, if_pos hR]
    refine (tendsto_balance (le_refl (0 : ℝ)) (hR.inv.isHermitian.add hA)
      hR.trace_pos (hr.add ha) ht
      (hm.mono fun y hy => hy.add (row_outer_psd y.2).isHermitian)).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y.1.PosDef)
    simp [hy]
  · unfold ContinuousWithinAt
    simp only [deltaPlus, if_pos hR]
    refine (tendsto_balance (le_refl (0 : ℝ)) (hR.inv.isHermitian.sub hA)
      hR.trace_pos (hr.sub ha) ht
      (hm.mono fun y hy => hy.sub (row_outer_psd y.2).isHermitian)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y.1.PosDef)
    simp [hy]

theorem continuous_deltaMinus (hR : R.PosDef) : Continuous (deltaMinus R) :=
  continuousOn_shifts.1.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => hR)

theorem continuous_deltaPlus (hR : R.PosDef) : Continuous (deltaPlus R) :=
  continuousOn_shifts.2.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => hR)

theorem measurable_deltaMinus :
    Measurable (fun x : SqMat n × (Fin n → ℝ) => deltaMinus x.1 x.2) := by
  classical
  have h := (continuousOn_shifts (n := n)).1.measurable_piecewise (continuous_const (y := (0 : ℝ))).continuousOn
    (measurableSet_posDef.preimage measurable_fst)
  convert h using 1
  funext x
  by_cases hx : x.1.PosDef <;> simp [Set.piecewise, hx, deltaMinus]

theorem measurable_deltaPlus :
    Measurable (fun x : SqMat n × (Fin n → ℝ) => deltaPlus x.1 x.2) := by
  classical
  have h := (continuousOn_shifts (n := n)).2.measurable_piecewise (continuous_const (y := (0 : ℝ))).continuousOn
    (measurableSet_posDef.preimage measurable_fst)
  convert h using 1
  funext x
  by_cases hx : x.1.PosDef <;> simp [Set.piecewise, hx, deltaPlus]

end SubGaussian.Manuscript
