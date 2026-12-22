import SingularValueBounds.GeneralUpper.MomVerified

open MeasureTheory Set
open scoped Matrix BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1600000

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : ι → ℝ} {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p g q : ℝ}

private theorem moment_of_group (D : ShiftData μ x Y X L p g q)
    {m coeff last : Fr} (hc : MomentBlock.checkGroup m coeff last=true)
    (hm : mass x≤m.val) (hg : coeff.val≤g) (hk : spectralTop x≤last.val)
    {j : ℕ} (hj : 2≤j) (hj15 : j≤15) (hL : 3≤j → L≤3) :
    (∫ ω,X ω^j ∂μ)≤momentTarget j L p := by
  have hx := fun i => (D.hx i).le
  obtain ⟨b,hb,hmB,hgB,hκ⟩ := MomentBlock.checkGroup_sound hc
    (spectralTop_bounds hx D.h2).1 hk
  have hbv := momentBlocks_verified
  rw [List.all_eq_true] at hbv
  have h := hbv b hb
  simp only [MomentBlock.verify,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨c,hc,hEq,hlo,hhi⟩ := MomentBlock.checkCoverage_sound h.1 hj hj15 D.hL hL
  have hcell := h.2 c hc
  simp only [MomentBlock.checkCell,Bool.and_eq_true] at hcell
  obtain ⟨⟨hcheck,hcaps⟩,hspec⟩ := hcell
  obtain ⟨hCoeff,hxz,hη,hηM,hMean⟩ := MomentBlock.checkCellCaps_sound hcaps hx D.h2 hκ
    (by simpa only [hmB] using hm)
  obtain ⟨hgap,hJ⟩ := MomentBlock.checkCellSpectrum_sound hspec spectralEvidence_verified
    D.hx D.h2 hκ hMean
  have hh := MomTestRow.sound hcheck D hlo hhi (hCoeff.le.trans (hgB.le.trans hg)) hxz hη hηM hgap hJ
  simpa only [hEq] using hh

private theorem mass_groups {m g : ℝ} (h : Level m g) :
    (m≤0.22 ∧ 1.67≤g) ∨ (m≤0.40 ∧ 1.72≤g) ∨
      (m≤0.70 ∧ 1.81≤g) ∨ (m≤1 ∧ 1.95≤g) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num

private theorem moment_from_groups (D : ShiftData μ x Y X L p g q)
    {m : ℝ} (hmg : Level m g) (hm : mass x≤m)
    {j : ℕ} (hj : 2≤j) (hj15 : j≤15) (hL : 3≤j → L≤3) :
    (∫ ω,X ω^j ∂μ)≤momentTarget j L p := by
  have hx := fun i => (D.hx i).le
  have hTop := spectralTop_bounds hx D.h2
  rcases mass_groups hmg with ⟨hm',hg⟩ | ⟨hm',hg⟩ | ⟨hm',hg⟩ | ⟨hm',hg⟩
  · have hd : spectralTop x≤0.47 := by
      apply (sq_le_sq₀ hTop.1 (by norm_num)).mp
      exact (mass_spectralTop_sq hx (by norm_num : (1:ℝ)/16≤0.22) (hm.trans hm')).trans (by norm_num)
    norm_num at hm' hg hd
    exact moment_of_group D (m:=⟨22,100⟩) (coeff:=⟨167,100⟩) (last:=⟨47,100⟩)
      (by decide +kernel) (by norm_num; exact hm.trans hm') (by norm_num; exact hg)
      (by norm_num; exact hd) hj hj15 hL
  · have hd : spectralTop x≤0.635 := by
      apply (sq_le_sq₀ hTop.1 (by norm_num)).mp
      exact (mass_spectralTop_sq hx (by norm_num : (1:ℝ)/16≤0.40) (hm.trans hm')).trans (by norm_num)
    norm_num at hm' hg hd
    exact moment_of_group D (m:=⟨40,100⟩) (coeff:=⟨172,100⟩) (last:=⟨635,1000⟩)
      (by decide +kernel) (by norm_num; exact hm.trans hm') (by norm_num; exact hg)
      (by norm_num; exact hd) hj hj15 hL
  · have hd : spectralTop x≤0.85 := by
      apply (sq_le_sq₀ hTop.1 (by norm_num)).mp
      exact (mass_spectralTop_sq hx (by norm_num : (1:ℝ)/16≤0.70) (hm.trans hm')).trans (by norm_num)
    norm_num at hm' hg hd
    exact moment_of_group D (m:=⟨70,100⟩) (coeff:=⟨181,100⟩) (last:=⟨85,100⟩)
      (by decide +kernel) (by norm_num; exact hm.trans hm') (by norm_num; exact hg)
      (by norm_num; exact hd) hj hj15 hL
  · norm_num at hg
    exact moment_of_group D (m:=1) (coeff:=⟨195,100⟩) (last:=1)
      (by decide +kernel) (by simpa only [Fr.val_one] using hm.trans hm')
      (by norm_num; exact hg) (by simpa only [Fr.val_one] using hTop.2) hj hj15 hL

/-- The complete finite moment estimates for a normalized general row. -/
theorem moments_of_shift (D : ShiftData μ x Y X L p g q)
    {m : ℝ} (hmg : Level m g) (hm : mass x≤m) :
    (∫ ω,X ω^2 ∂μ)≤p*(p+2*slopeScale L) ∧
    (∀ j : ℕ, 3≤j → j≤15 → L≤3 →
      (∫ ω,X ω^j ∂μ)≤p*(j.factorial:ℝ)*slopeScale L^(j-1)) := by
  constructor
  · simpa [momentTarget] using
      moment_from_groups D hmg hm (j:=2) (by decide) (by decide) (by omega)
  · intro j hj hj' hL
    simpa only [momentTarget,if_neg (show j≠2 by omega)] using
      moment_from_groups D hmg hm (show 2≤j by omega) hj' (fun _ => hL)

end
end SingularValueBounds.KL.GeneralUpper
