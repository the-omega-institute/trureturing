import Lake.Build.Common

open Lean Lake

/-- Recover the hash of the nested input tree serialized by Lake. -/
private partial def inputHash (inputs : Array (String × Json)) : Except String Hash := do
  let mut result := Hash.nil
  for (_, value) in inputs do
    let hash ← match value with
      | .arr _ => inputHash (← fromJson? value)
      | .str _ => fromJson? value
      | _ => throw "invalid Lake input trace"
    result := result.mix hash
  return result

private def checkTrace (path : String) : IO Unit := do
  let document ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let metadata : BuildMetadata ← IO.ofExcept <| fromJson? document
  unless document == toJson metadata do throw <| IO.userError s!"incomplete or incompatible Lake trace: {path}"
  if metadata.synthetic then
    unless metadata.inputs.isEmpty do throw <| IO.userError s!"invalid synthetic trace: {path}"
  else if metadata.inputs.isEmpty || (← IO.ofExcept <| inputHash metadata.inputs) != metadata.depHash then
    throw <| IO.userError s!"Lake input trace differs from its dependency hash: {path}"

private def readings (request : Json) : IO (Array String) := do
  let files : Array String ← IO.ofExcept <| request.getObjValAs? _ "files"
  let traces : Array String ← IO.ofExcept <| request.getObjValAs? _ "traces"
  let localTraces : Array String ← IO.ofExcept <| request.getObjValAs? _ "localTraces"
  for path in traces do checkTrace path
  let mut result := #[]
  for path in files do result := result.push (← computeBinFileHash path).hex
  for path in localTraces do
    let valid ← (checkTrace path).toBaseIO
    result := result.push (if valid.isOk then "valid" else "invalid")
  return result

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  if args == ["--stream"] then
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let response ← try
        pure <| Json.arr ((← readings (← IO.ofExcept (Json.parse line))).map toJson)
      catch error =>
        pure <| Json.str error.toString
      stdout.putStrLn response.compress
      stdout.flush
  else
    for value in ← readings (← IO.ofExcept (Json.parse (← stdin.readToEnd))) do
      stdout.putStrLn value
