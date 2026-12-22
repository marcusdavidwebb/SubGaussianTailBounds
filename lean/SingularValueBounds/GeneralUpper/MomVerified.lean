import SingularValueBounds.GeneralUpper.MomCompleteData

/-! Kernel verification of the generated moment data. -/
namespace SingularValueBounds.KL.GeneralUpper

set_option maxRecDepth 15000
set_option maxHeartbeats 50000000

private theorem verify_affineMoment0 : (affineMoment0.check && affineMoment0.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment1 : (affineMoment1.check && affineMoment1.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment2 : (affineMoment2.check && affineMoment2.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment3 : (affineMoment3.check && affineMoment3.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment4 : (affineMoment4.check && affineMoment4.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment5 : (affineMoment5.check && affineMoment5.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment6 : (affineMoment6.check && affineMoment6.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment7 : (affineMoment7.check && affineMoment7.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment8 : (affineMoment8.check && affineMoment8.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment9 : (affineMoment9.check && affineMoment9.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment10 : (affineMoment10.check && affineMoment10.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment11 : (affineMoment11.check && affineMoment11.checkCoverage) = true := by
  decide +kernel

private theorem verify_affineMoment12 : (affineMoment12.check && affineMoment12.checkCoverage) = true := by
  decide +kernel

private theorem verify_directMoment0 : directMoment0.check = true := by
  decide +kernel

private theorem verify_directMoment1 : directMoment1.check = true := by
  decide +kernel

private theorem verify_directMoment2 : directMoment2.check = true := by
  decide +kernel

private theorem verify_directMoment3 : directMoment3.check = true := by
  decide +kernel

private theorem verify_directMoment4 : directMoment4.check = true := by
  decide +kernel

private theorem verify_directMoment5 : directMoment5.check = true := by
  decide +kernel

private theorem verify_momentBlock0 : momentBlock0.verify = true := by
  decide +kernel

private theorem verify_momentBlock1 : momentBlock1.verify = true := by
  decide +kernel

private theorem verify_momentBlock2 : momentBlock2.verify = true := by
  decide +kernel

private theorem verify_momentBlock3 : momentBlock3.verify = true := by
  decide +kernel

private theorem verify_momentBlock4 : momentBlock4.verify = true := by
  decide +kernel

private theorem verify_momentBlock5 : momentBlock5.verify = true := by
  decide +kernel

private theorem verify_momentBlock6 : momentBlock6.verify = true := by
  decide +kernel

private theorem verify_momentBlock7 : momentBlock7.verify = true := by
  decide +kernel

private theorem verify_momentBlock8 : momentBlock8.verify = true := by
  decide +kernel

private theorem verify_momentBlock9 : momentBlock9.verify = true := by
  decide +kernel

private theorem verify_momentBlock10 : momentBlock10.verify = true := by
  decide +kernel

private theorem verify_momentBlock11 : momentBlock11.verify = true := by
  decide +kernel

private theorem verify_momentBlock12 : momentBlock12.verify = true := by
  decide +kernel

private theorem verify_momentBlock13 : momentBlock13.verify = true := by
  decide +kernel

private theorem verify_momentBlock14 : momentBlock14.verify = true := by
  decide +kernel

private theorem verify_momentBlock15 : momentBlock15.verify = true := by
  decide +kernel

private theorem verify_momentBlock16 : momentBlock16.verify = true := by
  decide +kernel

private theorem verify_momentBlock17 : momentBlock17.verify = true := by
  decide +kernel

private theorem verify_momentBlock18 : momentBlock18.verify = true := by
  decide +kernel

private theorem verify_momentBlock19 : momentBlock19.verify = true := by
  decide +kernel

private theorem verify_momentBlock20 : momentBlock20.verify = true := by
  decide +kernel

private theorem verify_momentBlock21 : momentBlock21.verify = true := by
  decide +kernel

private theorem verify_momentBlock22 : momentBlock22.verify = true := by
  decide +kernel

private theorem verify_momentBlock23 : momentBlock23.verify = true := by
  decide +kernel

private theorem verify_momentBlock24 : momentBlock24.verify = true := by
  decide +kernel

private theorem verify_momentBlock25 : momentBlock25.verify = true := by
  decide +kernel

private theorem verify_momentBlock26 : momentBlock26.verify = true := by
  decide +kernel

private theorem verify_momentBlock27 : momentBlock27.verify = true := by
  decide +kernel

private theorem verify_momentBlock28 : momentBlock28.verify = true := by
  decide +kernel

private theorem verify_momentBlock29 : momentBlock29.verify = true := by
  decide +kernel

private theorem verify_momentBlock30 : momentBlock30.verify = true := by
  decide +kernel

private theorem verify_momentBlock31 : momentBlock31.verify = true := by
  decide +kernel

theorem spectralEvidence_verified : MomentBlock.spectralEvidence = true := by
  simp only [MomentBlock.spectralEvidence, affineRows, directRows, List.all_cons,
    List.all_nil, Bool.true_and,
    verify_affineMoment0, verify_affineMoment1, verify_affineMoment2, verify_affineMoment3, verify_affineMoment4, verify_affineMoment5, verify_affineMoment6, verify_affineMoment7, verify_affineMoment8, verify_affineMoment9, verify_affineMoment10, verify_affineMoment11, verify_affineMoment12, verify_directMoment0, verify_directMoment1, verify_directMoment2, verify_directMoment3, verify_directMoment4, verify_directMoment5]

theorem momentBlocks_verified : momentBlocks.all MomentBlock.verify = true := by
  simp only [momentBlocks, List.all_cons, List.all_nil, Bool.true_and,
    verify_momentBlock0, verify_momentBlock1, verify_momentBlock2, verify_momentBlock3, verify_momentBlock4, verify_momentBlock5, verify_momentBlock6, verify_momentBlock7, verify_momentBlock8, verify_momentBlock9, verify_momentBlock10, verify_momentBlock11, verify_momentBlock12, verify_momentBlock13, verify_momentBlock14, verify_momentBlock15, verify_momentBlock16, verify_momentBlock17, verify_momentBlock18, verify_momentBlock19, verify_momentBlock20, verify_momentBlock21, verify_momentBlock22, verify_momentBlock23, verify_momentBlock24, verify_momentBlock25, verify_momentBlock26, verify_momentBlock27, verify_momentBlock28, verify_momentBlock29, verify_momentBlock30, verify_momentBlock31]

end SingularValueBounds.KL.GeneralUpper
