import Lean

/-! # Check the structure of the manuscript proof

Start from the existential theorem in an isolated private import. Each row below
identifies a theorem used by a previously checked proof and names its defining
module. Search values only, including intermediate private lemmas. This check
supplements exact types, import isolation, source review and kernel replay.
-/

open Lean

private def owner? (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  return env.header.moduleNames[i.toNat]!

private def manuscript := `SingularValueBounds.Manuscript

private def requireTheorem (env : Environment) (n moduleName : Name) : IO Unit := do
  unless owner? env n == some (manuscript ++ moduleName) do
    throw <| IO.userError s!"Missing or misplaced manuscript theorem: {n}"
  let some info := env.checked.get.find? n | throw <| IO.userError s!"Missing declaration: {n}"
  unless info.isTheorem && (info.value? (allowOpaque := true)).isSome do
    throw <| IO.userError s!"Expected a theorem with a proof body: {n}"

-- Search through declarations owned by this proof, including compiler-generated
-- auxiliary declarations. A library theorem cannot depend on a project theorem.
private def bodyPath (env : Environment) (src dst : Name) : IO (List Name) := do
  let mut seen : NameSet := {}
  let mut pending := [[src]]
  while let path :: rest := pending do
    pending := rest
    let some n := path.head? | continue
    if n == dst then return path.reverse
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.checked.get.find? n | throw <| IO.userError s!"Missing dependency: {n}"
    if let some body := info.value? (allowOpaque := true) then
      for dep in body.getUsedConstantsAsSet.toList do
        if let some modName := owner? env dep then
          if manuscript.isPrefixOf modName then
            pending := (dep :: path) :: pending
  throw <| IO.userError s!"No proof-body dependency from {src} to {dst}"

-- Each triple gives the source, the destination and the destination's file.
private def obligations : List (Name × Name × Name) := [
  (`main, `symbolic, `Results),
  (`symbolic, `of_shift_bound, `Results),
  (`symbolic, `shift_lemma, `Lemma),
  (`of_shift_bound, `edge_le, `Results),
  (`of_shift_bound, `slopes, `Results),
  (`of_shift_bound, `lower_tail, `Tails),
  (`of_shift_bound, `upper_tail, `Tails),
  (`lower_tail, `lower_shift_tail, `Tails),
  (`upper_tail, `upper_shift_tail, `Tails),
  (`of_shift_bound, `process_bound, `Process),
  (`process_bound, `total_distance, `Process),
  (`process_bound, `terminal_separation, `Spectrum),
  (`terminal_separation, `gram_all, `Spectrum),
  (`terminal_separation, `strict_separation, `Spectrum),
  (`process_bound, `construct_barriers, `Construction),
  (`construct_barriers, `start_barrier, `Construction),
  (`start_barrier, `initial_potential, `Budget),
  (`construct_barriers, `advance_barrier, `Construction),
  (`advance_barrier, `correction_spec, `Correction),
  (`correction_spec, `correction_le_iff, `Correction),
  (`advance_barrier, `trace_loss, `Correction),
  (`trace_loss, `resolvent_identity, `Correction),
  (`advance_barrier, `correction_cost, `Budget),
  (`process_bound, `sum_corrections, `Construction),
  (`sum_corrections, `correction_sum, `Budget),
  (`correction_sum, `initial_slack, `Budget),
  (`process_bound, `sum_shifts, `Process),
  (`process_bound, `exponential_markov, `Iteration),
  (`sum_shifts, `walk_bound, `Iteration),
  (`walk_bound, `independent_step, `Iteration),
  (`sum_shifts, `measurable_advance, `Construction),
  (`measurable_advance, `measurable_correction, `Correction),
  (`measurable_advance, `measurable_deltaMinus, `Shifts),
  (`measurable_advance, `measurable_deltaPlus, `Shifts),
  (`measurable_deltaPlus, `continuousOn_shifts, `Shifts),
  (`shift_lemma, `shift_mgf, `Lemma),
  (`shift_mgf, `deltaMinus_spec, `Shifts),
  (`shift_mgf, `deltaPlus_spec, `Shifts),
  (`deltaPlus_spec, `profile_exists, `ResolventRoot),
  (`profile_exists, `profile_pole, `ResolventRoot),
  (`profile_exists, `profile_atTop, `ResolventRoot),
  (`deltaMinus_spec, `profile_strictAnti, `ResolventRoot),
  (`shift_mgf, `U_mean, `Projection),
  (`shift_mgf, `U_scale, `Projection),
  (`U_scale, `U_projection, `Projection),
  (`U_scale, `unit_projection_iff, `Vector),
  (`shift_mgf, `shift_comparison_minus, `Comparison),
  (`shift_comparison_minus, `lower_trace_loss, `Comparison),
  (`shift_comparison_minus, `lower_trace_estimate, `Comparison),
  (`shift_mgf, `shift_comparison_plus, `Comparison),
  (`shift_comparison_plus, `V_antitone, `ResolventBounds),
  (`shift_comparison_plus, `upper_trace_gain, `Comparison),
  (`upper_trace_gain, `rank_one_denominator, `ResolventUpdate),
  (`shift_mgf, `V_mgf, `Weights),
  (`V_mgf, `V_trace_bound, `Weights),
  (`V_mgf, `VMatrix_bounds, `Weights),
  (`V_mgf, `quadratic_mgf, `Quadratic),
  (`quadratic_mgf, `diagonal_mgf, `Gaussian),
  (`diagonal_mgf, `gaussian_comparison, `Gaussian),
  (`shift_mgf, `shiftMGF_of_scalar, `Reduced),
  (`shiftMGF_of_scalar, `Xminus_le_shift, `ScalarShifts),
  (`shiftMGF_of_scalar, `shift_le_Xplus, `ScalarShifts),
  (`shiftMGF_of_scalar, `reduced_shift_mgf, `ScalarCenter),
  (`reduced_shift_mgf, `shift_center_mgf, `ScalarCenter),
  (`shift_center_mgf, `centered_scalar_mgf, `Scalar),
  (`shift_center_mgf, `PsiScale.center, `Scale),
  (`shiftMGF_of_scalar, `shift_norm_mean, `Reduced),
  (`shift_norm_mean, `weighted_V_mgf, `ScalarWeight),
  (`weighted_V_mgf, `PsiScale.second_moment, `Scale),
  (`shift_norm_mean, `Xminus_scale, `ScalarShifts),
  (`shift_norm_mean, `Xplus_scale, `ScalarShifts),
  (`Xplus_scale, `Xplus_tail, `ScalarShifts),
  (`Xplus_tail, `Xplus_large, `ScalarShifts),
  (`Xplus_scale, `PsiScale.of_tail, `ScalarTail),
  (`shift_norm_mean, `Xminus_mean, `Means),
  (`Xminus_mean, `Xminus_pointwise, `Means),
  (`shift_norm_mean, `Xplus_mean, `Means),
  (`Xplus_mean, `Xplus_pointwise, `Means)
]

private def audit (env : Environment) (edges : List (Name × Name × Name)) : IO Unit := do
  let ns := `SubGaussian.Manuscript
  requireTheorem env (ns ++ `main) `Results
  let mut reached : NameSet := ({} : NameSet).insert `main
  for (src, dst, modName) in edges do
    unless reached.contains src && src != dst do
      throw <| IO.userError s!"Invalid proof-path obligation: {src} to {dst}"
    requireTheorem env (ns ++ dst) modName
    let path ← bodyPath env (ns ++ src) (ns ++ dst)
    IO.println s!"MANUSCRIPT_PATH {modName} {String.intercalate " -> " (path.map toString)}"
    reached := reached.insert dst
  IO.println s!"MANUSCRIPT_PATHS_COMPLETE {edges.length} proof dependencies"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `SingularValueBounds.Manuscript.Results }] {}
    (loadExts := false) (level := .private)
  audit env obligations
