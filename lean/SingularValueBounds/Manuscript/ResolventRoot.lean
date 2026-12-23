import SingularValueBounds.Manuscript.Resolvent

/-! # Scalar root behind the shifts and correction

On the open spectral interval the potential of the inverse is continuous,
strictly decreasing, infinite at the pole and zero at infinity. The same
argument works at c = 0 (trace, §3) and c > 0 (correction, §2).
-/

open Matrix Filter Topology Unitary

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ}

variable {R B : (SqMat n)} {s t c ε : ℝ}

/-- Potential along a scalar displacement of a Hermitian matrix. -/
def profile (c : ℝ) (B : (SqMat n)) (s : ℝ) := potential c (B + s • (1 : (SqMat n)))⁻¹

theorem continuous_potential (c : ℝ) : Continuous (potential (n := n) c) := by
  open scoped Matrix.Norms.Frobenius in
    exact continuous_id.matrix_trace.add (continuous_const.mul continuous_norm)

theorem continuousAt_inv_pd (hR : R.PosDef) : ContinuousAt Inv.inv R :=
  continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hR.det_pos.ne')

theorem continuousAt_profile (c : ℝ) (h : (B + s • (1 : (SqMat n))).PosDef) :
    ContinuousAt (profile c B) s := by
  exact (continuous_potential c).continuousAt.comp
    ((continuousAt_inv_pd h).comp (f := fun t => B + t • (1 : SqMat n)) (continuous_const.add (continuous_id.smul continuous_const)).continuousAt)

variable {d : Fin n → ℝ}

theorem profile_diag (c : ℝ) (Q : unitary (SqMat n)) (hd : ∀ i, 0 < d i + s) :
    profile c (basisDiag Q d) s =
      (∑ i, (d i + s)⁻¹) + c * Real.sqrt (∑ i, ((d i + s)⁻¹) ^ 2) := by
  have hi : ∀ i, 0 < (d i + s)⁻¹ := fun i => inv_pos.mpr (hd i)
  rw [profile, potential, basisDiag_add_scalar, basisDiag_inv hd, basisDiag_trace,
    ← basisDiag_fro_sq Q hi, Real.sqrt_sq]
  open scoped Matrix.Norms.Frobenius in exact norm_nonneg _

variable [NeZero n]

theorem profile_strictAnti (hc : 0 ≤ c) (hB : B.IsHermitian) :
    StrictAntiOn (profile c B) {s : ℝ | (B + s • (1 : (SqMat n))).PosDef} := by
  intro s hs t ht hst
  change (B + s • (1 : (SqMat n))).PosDef at hs
  change (B + t • (1 : (SqMat n))).PosDef at ht
  rw [basisDiag_spectral hB, basisDiag_add_scalar, basisDiag_posDef] at hs ht
  rw [basisDiag_spectral hB, profile_diag c _ hs, profile_diag c _ ht]
  have hlt : ∀ i, (hB.eigenvalues i + t)⁻¹ < (hB.eigenvalues i + s)⁻¹ :=
    fun i => (inv_lt_inv₀ (ht i) (hs i)).2 (by linarith)
  refine add_lt_add_of_lt_of_le (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => hlt i)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc)
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (inv_pos.mpr (ht i)).le (hlt i).le _

theorem profile_atTop (c : ℝ) (hB : B.IsHermitian) :
    Tendsto (profile c B) atTop (𝓝 0) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ hB.eigenvalues Finset.univ_nonempty
  have ht (i : Fin n) : Tendsto (fun s : ℝ => (hB.eigenvalues i + s)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp (f := fun s : ℝ => hB.eigenvalues i + s)
    exact tendsto_atTop.2 fun b => (eventually_ge_atTop (b - hB.eigenvalues i)).mono
      fun s hs => by linarith
  have h := (tendsto_finsetSum Finset.univ (fun i _ => ht i)).add
    ((tendsto_finsetSum Finset.univ (fun i _ => (ht i).pow 2)).sqrt.const_mul c)
  simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, Real.sqrt_zero,
    mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (-hB.eigenvalues j)] with s hs
  conv_rhs => rw [basisDiag_spectral hB]
  exact (profile_diag (d := hB.eigenvalues) (s := s) c _ (fun i => by linarith [hj i (Finset.mem_univ i)])).symm

omit [NeZero n] in
theorem profile_pole (hc : 0 ≤ c) (Q : unitary (SqMat n)) {j : Fin n} (hj : ∀ i, d j ≤ d i) :
    Tendsto (profile c (basisDiag Q d)) (𝓝[>] (-d j)) atTop := by
  have h : Tendsto (fun s => d j + s) (𝓝[>] (-d j)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hh : Continuous (fun s : ℝ => d j + s) := continuous_const.add continuous_id
      have ht : Tendsto (fun s => d j + s) (𝓝[>] (-d j)) (𝓝 (d j + -d j)) :=
        hh.continuousWithinAt
      simpa using ht
    · filter_upwards [self_mem_nhdsWithin] with s (hs : -d j < s)
      exact show 0 < d j + s by linarith
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp h)
  filter_upwards [self_mem_nhdsWithin] with s (hs : -d j < s)
  have hp : ∀ i, 0 < d i + s := fun i => by linarith [hj i]
  rw [profile_diag c Q hp]
  exact le_add_of_le_of_nonneg
    (Finset.single_le_sum (f := fun i => (d i + s)⁻¹)
      (fun i _ => (inv_pos.mpr (hp i)).le) (Finset.mem_univ j))
    (mul_nonneg hc (Real.sqrt_nonneg _))

theorem profile_exists (hc : 0 ≤ c) (hB : B.IsHermitian) (he : 0 < ε) :
    ∃ s : ℝ, (B + s • (1 : (SqMat n))).PosDef ∧ profile c B s = ε := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ hB.eigenvalues Finset.univ_nonempty
  have hp : ∀ s ∈ Set.Ioi (-hB.eigenvalues j), (B + s • (1 : (SqMat n))).PosDef := by
    intro s hs
    rw [basisDiag_spectral hB, basisDiag_add_scalar, basisDiag_posDef]
    exact fun i => by linarith [show -hB.eigenvalues j < s from hs, hj i (Finset.mem_univ i)]
  have ht : Tendsto (profile c B) (𝓝[>] (-hB.eigenvalues j)) atTop := by
    conv => arg 1; rw [basisDiag_spectral hB]
    exact profile_pole hc _ fun i => hj i (Finset.mem_univ i)
  obtain ⟨s, hs, h⟩ := (isPreconnected_Ioi (a := -hB.eigenvalues j)).intermediate_value₂_eventually₂
    (le_principal_iff.mpr (Ioi_mem_atTop _)) (le_principal_iff.mpr (self_mem_nhdsWithin (a := -hB.eigenvalues j)))
    (f := profile c B) (g := fun _ => ε)
    (fun s hs => (continuousAt_profile c (hp s hs)).continuousWithinAt) continuousOn_const
    ((profile_atTop c hB).eventually_le_const he) (ht.eventually_ge_atTop ε)
  exact ⟨s, hp s hs, h⟩

/-- The unique admissible root. Behaviour off the natural domain is immaterial. -/
def balance (c ε : ℝ) (B : (SqMat n)) : ℝ := by
  classical
  exact if h : 0 ≤ c ∧ B.IsHermitian ∧ 0 < ε then
    (profile_exists h.1 h.2.1 h.2.2).choose else 0

theorem balance_spec (hc : 0 ≤ c) (hB : B.IsHermitian) (he : 0 < ε) :
    (B + balance c ε B • (1 : (SqMat n))).PosDef ∧ profile c B (balance c ε B) = ε := by
  rw [balance, dif_pos ⟨hc, hB, he⟩]
  exact (profile_exists hc hB he).choose_spec

end SubGaussian.Manuscript
end

/-! # Joint continuity of the balancing root

Positive definiteness is relatively open among Hermitian matrices. We test
the potential on both sides of the root, keeping the test points fixed as
the matrix and target vary. This avoids a measurable choice of eigenvectors.
-/

open Matrix Filter Topology Unitary

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ}

variable {R B : (SqMat n)} {s t c ε : ℝ}

/-- Strict positivity of the real quadratic form is open, by compactness
of the unit sphere (any norm suffices). -/
theorem quadratic_pos_open :
    IsOpen {A : SqMat n | ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x} := by
  refine isOpen_iff_mem_nhds.mpr fun A hA => ?_
  have h : ∀ᶠ B in 𝓝 A, ∀ y ∈ Metric.sphere (0 : Fin n → ℝ) 1, 0 < y ⬝ᵥ B *ᵥ y := by
    apply (isCompact_sphere (0 : Fin n → ℝ) 1).eventually_forall_of_forall_eventually
    intro y hy
    have hy' : y ≠ 0 := by rintro rfl; simp at hy
    have hc : Continuous (fun p : SqMat n × (Fin n → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2) :=
      continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
    exact hc.continuousAt.eventually_const_lt (hA y hy')
  refine h.mono fun B hB x hx => ?_
  have hm : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hz := hB _ hm
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hz
  have hn := (inv_pos.mpr (norm_pos_iff.mpr hx)).le
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hz hn) hn

theorem posDef_iff_quadratic_pos :
    R.PosDef ↔ R.IsHermitian ∧ ∀ x, x ≠ 0 → 0 < x ⬝ᵥ R *ᵥ x := by
  simp [posDef_iff_dotProduct_mulVec, star_trivial]

theorem measurableSet_posDef : MeasurableSet {A : SqMat n | A.PosDef} := by
  simp_rw [posDef_iff_quadratic_pos]
  exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).measurableSet.inter
    quadratic_pos_open.measurableSet

variable {α : Type*} {l : Filter α} {f : α → SqMat n} {u : α → ℝ}

theorem eventually_posDef (h : Tendsto f l (𝓝 R)) (he : ∀ᶠ x in l, (f x).IsHermitian)
    (hR : R.PosDef) : ∀ᶠ x in l, (f x).PosDef := by
  filter_upwards [he, h.eventually (quadratic_pos_open.eventually_mem
    (posDef_iff_quadratic_pos.mp hR).2)] with x hx hx'
  exact posDef_iff_quadratic_pos.mpr ⟨hx, hx'⟩

theorem hermitian_add_scalar (hB : B.IsHermitian) (s : ℝ) :
    (B + s • (1 : SqMat n)).IsHermitian :=
  hB.add (isHermitian_one.smul (IsSelfAdjoint.all _))

theorem eventually_profile (c : ℝ) (h : Tendsto f l (𝓝 B))
    (he : ∀ᶠ x in l, (f x).IsHermitian) (hs : (B + s • (1 : SqMat n)).PosDef) :
    (∀ᶠ x in l, (f x + s • (1 : SqMat n)).PosDef) ∧
    Tendsto (fun x => profile c (f x) s) l (𝓝 (profile c B s)) := by
  have h' := h.add (tendsto_const_nhds (x := s • (1 : SqMat n)))
  exact ⟨eventually_posDef h' (he.mono fun _ hx => hermitian_add_scalar hx s) hs,
    (continuous_potential c).continuousAt.tendsto.comp ((continuousAt_inv_pd hs).tendsto.comp h')⟩

variable [NeZero n]

/-- The bracketing argument for both signs and the least correction. -/
theorem tendsto_balance (hc : 0 ≤ c) (hB : B.IsHermitian) (hε : 0 < ε)
    (hf : Tendsto f l (𝓝 B)) (hu : Tendsto u l (𝓝 ε))
    (he : ∀ᶠ x in l, (f x).IsHermitian) :
    Tendsto (fun x => balance c (u x) (f x)) l (𝓝 (balance c ε B)) := by
  let r := balance c ε B
  obtain ⟨hr, hr'⟩ := balance_spec hc hB hε
  have hp : ∀ᶠ t in 𝓝 r, (B + t • (1 : SqMat n)).PosDef :=
    eventually_posDef (tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds))
      (.of_forall fun t => hermitian_add_scalar hB t) hr
  have hu' := hu.eventually_const_lt hε
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t, ⟨ht, hat⟩, htr⟩ := ((hp.and (eventually_gt_nhds ha)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio r)) |>.and self_mem_nhdsWithin).exists
    have hlt : ε < profile c B t := hr' ▸ profile_strictAnti hc hB ht hr htr
    obtain ⟨ht', h⟩ := eventually_profile c hf he ht
    filter_upwards [he, hu', ht', hu.eventually_lt h hlt] with x hx hx' htx hltx
    obtain ⟨h₁, h₂⟩ := balance_spec hc hx hx'
    exact lt_trans hat ((profile_strictAnti hc hx).lt_iff_gt h₁ htx |>.mp (by rw [h₂]; exact hltx))
  · intro b hb
    obtain ⟨t, ⟨ht, htb⟩, hrt⟩ := ((hp.and (eventually_lt_nhds hb)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi r)) |>.and self_mem_nhdsWithin).exists
    have hlt : profile c B t < ε := hr' ▸ profile_strictAnti hc hB hr ht hrt
    obtain ⟨ht', h⟩ := eventually_profile c hf he ht
    filter_upwards [he, hu', ht', h.eventually_lt hu hlt] with x hx hx' htx hltx
    obtain ⟨h₁, h₂⟩ := balance_spec hc hx hx'
    exact lt_trans ((profile_strictAnti hc hx).lt_iff_gt htx h₁ |>.mp (by rw [h₂]; exact hltx)) htb

end SubGaussian.Manuscript
