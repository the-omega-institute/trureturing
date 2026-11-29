import Lean

open Lean

/-- Compare the public extension entries that carry aliases, syntax, elaborators and instances. -/
private def publicInterface (data : ModuleData) : IO ByteArray := do
  let extensions := #[aliasExtension.name, Parser.parserExtension.ext.name, Meta.instanceExtension.ext.name,
    Elab.macroAttribute.ext.ext.name, Elab.Term.termElabAttribute.ext.ext.name,
    Meta.simpExtension.ext.name]
  let entries := data.entries.filter fun (name, _) => extensions.contains name
  return ← IO.FS.withTempFile fun _ path => do
    saveModuleData path `OmegaImportInterface { (default : ModuleData) with entries }
    IO.FS.readBinFile path

/-- Read public registrations and the complete private kernel declarations of the candidate. -/
private def localInterface (path : System.FilePath) : IO (Array ConstantInfo × Array ConstantInfo × ByteArray) := do
  let (exported, _) ← readModuleData path
  let constants ← if exported.isModule then do
    let parts ← readModuleDataParts #[path, path.addExtension "server", path.addExtension "private"]
    let some (data, _) := parts.back? | throw <| IO.userError s!"missing artifact {path}"
    pure data.constants
  else
    pure exported.constants
  let sorted (cs : Array ConstantInfo) := cs.qsort fun a b => Name.quickLt a.name b.name
  return (sorted constants, sorted exported.constants, ← publicInterface exported)

/-- Report kernel declarations separately from equality so the caller can include checked examples. -/
def main (args : List String) : IO Unit := do
  let [before, after] := args | throw <| IO.userError "expected two module artifacts"
  let original ← localInterface before
  IO.println (Json.mkObj [("declared", toJson (!original.1.isEmpty)),
    ("equal", toJson (original == (← localInterface after)))]).compress
