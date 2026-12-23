import Lean

/-! Report the source headers and the isolated compiled closure of Results.
The caller compares structural module names with ModuleReplay’s freshly
generated trusted inventory. No candidate initializer or extension runs. -/

open Lean

-- Use ModuleReplay's structural encoding, including quoted components.
private def nameKey : Name → String
  | .anonymous => ""
  | .str parent value => nameKey parent ++ "s" ++ toString value.utf8ByteSize ++ ":" ++ value
  | .num parent value => nameKey parent ++ "n" ++ toString value ++ ";"

private def names (imports : Array Import) : Json :=
  toJson (imports.map fun i => (nameKey i.module, i.module.toString))

private def sourceHeaders (paths : List String) : IO Json := do
  let mut records := #[]
  for path in paths do
    let input ← IO.FS.readFile path
    let (imports, _, messages) ← Elab.parseImports input (some path)
    if messages.hasErrors then
      throw <| IO.userError s!"Cannot parse import header: {path}"
    records := records.push (Json.mkObj [("path", toJson path), ("imports", names imports)])
  return toJson records

private def compiledClosure : IO Json := do
  let env ← importModules #[{ module := `SingularValueBounds.Manuscript.Results }] {}
    (loadExts := false) (level := .private)
  let mut records := #[]
  for i in [:env.allImportedModuleNames.size] do
    let name := env.allImportedModuleNames[i]!
    let mut fields := [("key", toJson (nameKey name)), ("name", toJson name.toString)]
    if name == `MainTheoremStatement || (`SingularValueBounds).isPrefixOf name then
      let data := env.header.moduleData[i]!
      if data.isModule then
        throw <| IO.userError s!"Split project module artifact: {name}"
      fields := ("path", toJson (← findOLean name).toString) ::
        ("imports", names data.imports) :: fields
    records := records.push (Json.mkObj fields)
  return toJson records

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let paths := match args with | "--" :: rest => rest | _ => args
  let source ← sourceHeaders paths
  let compiled ← compiledClosure
  IO.println (Json.mkObj [("source", source), ("compiled", compiled)]).compress
