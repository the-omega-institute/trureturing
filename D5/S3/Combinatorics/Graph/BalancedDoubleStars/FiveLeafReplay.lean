/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafReplay
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafReplay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case119/Batch1.no119; instance=D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case119/Batch1.case119
   digest: Kernel replay of ordered resolution batches. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeafClauses
import Std.Tactic.BVDecide.LRAT.Parser

/-! Every stored clause is a Lean theorem over its branch formula.
Later modules refer to those theorems when checking the next resolution batch. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Replay

open Lean Elab Command Meta
open Mathlib.Tactic.Sat
open Std (HashMap)
open Std.Tactic.BVDecide.LRAT

private def atom (depth : Nat) (lit : Int) : Expr :=
  mkApp (mkBVar (depth+1)) (mkRawNatLit (lit.natAbs-1))

private def negation (depth : Nat) (lit : Int) : Expr :=
  if lit > 0 then mkApp (mkConst ``Not) (atom depth lit) else atom depth lit

/-- Compute the curried type once so inference can apply a clause without reducing its list. -/
private def clauseType (ctx : Expr) (lits : Array Int) : Expr := Id.run do
  let mut result := mkConst ``False
  for i in (List.range lits.size).reverse do
    result := mkForall `h .default (negation i lits[i]!) result
  return mkForall `v .default (mkConst ``Sat.Valuation) <|
    mkForall `hv .default (mkApp2 (mkConst ``Sat.Valuation.satisfies_fmla) (mkBVar 0) ctx) result

/-- Build a straight-line term whose only hypotheses are the exact previously checked clauses.
Each unit derivation is bound once, so using it multiple times does not duplicate the term. -/
private def proofStep (db : HashMap Nat Mathlib.Tactic.Sat.Clause)
    (target : Array Int) (hints : Array Nat) (ctx : Expr) : Except String Expr := do
  let mut falsified : HashMap Int Nat := {}
  for i in [:target.size] do
    falsified := falsified.insert target[i]! (i+1)
  let mut units : Array (Expr × Expr) := #[]
  for id in hints do
    let some cl := db[id]? | throw s!"missing hint {id}"
    let mut remaining := none
    for lit in cl.lits do
      unless falsified.contains lit do
        if remaining.isSome then throw s!"non-unit hint {id}"
        remaining := some lit
    let depth := target.size + units.size
    let localDepth := depth + if remaining.isSome then 1 else 0
    let mut reason := mkApp2 cl.proof (mkBVar (localDepth+1)) (mkBVar localDepth)
    for lit in cl.lits do
      reason := mkApp reason (mkBVar (match falsified[lit]? with
        | some seen => localDepth - seen
        | none => 0))
    if let some lit := remaining then
      let contra := mkLambda `hu .default (negation depth lit) reason
      let pr := if lit > 0 then
        mkApp2 (mkConst ``Classical.byContradiction) (atom depth lit) contra
        else contra
      units := units.push (negation depth (-lit), pr)
      falsified := falsified.insert (-lit) (depth+1)
    else
      let mut value := units.foldr (fun (dom, pr) body => .letE `unitFact dom pr body false) reason
      for i in (List.range target.size).reverse do
        value := mkLambda `h .default (negation i target[i]!) value
      return mkLambda `v .default (mkConst ``Sat.Valuation) <|
        mkLambda `hv .default (mkApp2 (mkConst ``Sat.Valuation.satisfies_fmla) (mkBVar 0) ctx) value
  throw "no RUP conflict"

private def sextet (c : UInt8) : Option UInt8 :=
  if 65 ≤ c && c ≤ 90 then some (c - 65)
  else if 97 ≤ c && c ≤ 122 then some (c - 71)
  else if 48 ≤ c && c ≤ 57 then some (c + 4)
  else if c == 43 then some 62
  else if c == 47 then some 63
  else none

private def decode (input : String) : Except String ByteArray := do
  let text := input.toUTF8
  unless text.size % 4 == 0 do throw "invalid base64 size"
  let mut output := ByteArray.emptyWithCapacity (text.size / 4 * 3)
  for group in [:text.size / 4] do
    let start := 4 * group
    let some a := sextet text[start]! | throw "invalid base64"
    let some b := sextet text[start+1]! | throw "invalid base64"
    output := output.push ((a <<< 2) ||| (b >>> 4))
    let tail := start + 4 == text.size
    if let some c := sextet text[start+2]! then
      output := output.push ((b <<< 4) ||| (c >>> 2))
      if let some d := sextet text[start+3]! then
        output := output.push ((c <<< 6) ||| d)
      else unless tail && text[start+3]! == 61 do throw "invalid base64 padding"
    else unless tail && text[start+2]! == 61 && text[start+3]! == 61 do
      throw "invalid base64 padding"
  return output
private def theoremDecl (name : Name) (type value : Expr) : MetaM Expr :=
  ColoringCertificates.prove name type value

private def formulaDecl (name : Name) (value : Expr) : MetaM Expr :=
  ColoringCertificates.define name (mkConst ``Sat.Fmla) value

private def parent (left right : Expr) : Expr :=
  mkApp2 (mkConst ``Sat.Fmla.and) left right

private def one (clause : Expr) : Expr :=
  mkApp (mkConst ``Sat.Fmla.one) clause

private def satisfies (val formula : Expr) : Expr :=
  mkApp2 (mkConst ``Sat.Valuation.satisfies_fmla) val formula

private structure FormulaInput where
  numVars : Nat
  rows : Array (Array Int)
  tags : String

private def parseFormula (contents : String) : MetaM FormulaInput := do
  let json ← Lean.ofExcept (Json.parse contents)
  let cnf ← Lean.ofExcept ((json.getObjVal? "cnf").bind Json.getStr?)
  let tags ← Lean.ofExcept ((json.getObjVal? "tags").bind Json.getStr?)
  let .success pos (numVars, rows) := Parser.parseDimacs ⟨cnf, cnf.startPos⟩
    | throwError "invalid DIMACS input"
  unless pos.2 == pos.1.endPos && !rows.isEmpty &&
      rows.all (·.all fun lit => lit != 0 && lit.natAbs ≤ numVars) do
    throwError "invalid DIMACS dimensions"
  return {numVars, rows, tags}

private partial def declareCoverage (name : Name) (args : Array Expr)
    (val : Expr) (derive : String × List Nat → MetaM Expr)
    (rows : Array (Array Int)) (reasons : Array (String × List Nat))
    (start stop : Nat) : MetaM (Expr × Expr) := do
  if stop - start == 1 then
    let clause := buildClause rows[start]!
    let formula ← formulaDecl name (one clause)
    let sat := mkApp3 (mkConst ``ColoringCertificates.satisfies_of_orList) val clause
      (← derive reasons[start]!)
    return (formula, mkApp3 (mkConst ``ColoringCertificates.satisfies_one) val clause sat)
  let pivot := start + (stop - start) / 2
  let (left, leftSat) ← declareCoverage (name ++ `l) args val derive rows reasons start pivot
  let (right, rightSat) ← declareCoverage (name ++ `r) args val derive rows reasons pivot stop
  let formula ← formulaDecl name (parent left right)
  let sat := mkApp5 (mkConst ``ColoringCertificates.satisfies_and)
    val left right leftSat rightSat
  if stop - start < 32 then return (formula, sat)
  let proof ← try
      theoremDecl (name ++ `sat) (← mkForallFVars args (satisfies val formula))
        (← mkLambdaFVars args sat)
    catch e =>
      throwError "coverage of clauses {(start + 1 : Nat)}–{stop}: {e.toMessageData}"
  return (formula, mkAppN proof args)

private def prepareFormula (name : Name) (r s : Nat) (input : FormulaInput) : MetaM Unit := do
  let (atoms, reasons) ← ColoringCertificates.parseTags input.tags
  unless atoms.size == input.numVars && !atoms.isEmpty && input.rows.size == reasons.size do
    throwError "CNF, numVars and clause reasons disagree"
  let assignment ← ColoringCertificates.assignment 5 (name ++ `assignment) atoms decodeAtom
  withLocalDeclD `chi (ColoringCertificates.coloringType 5) fun χ => do
    withLocalDeclD `bad (mkApp2 (mkConst ``ColoringConstraints.Bad) (toExpr 5) χ) fun bad => do
      withLocalDeclD `lower (mkApp3 (mkConst ``LowerBound) χ (toExpr r) (toExpr s)) fun lower => do
        withLocalDeclD `root (mkApp3 (mkConst ``RootRow) χ (toExpr r) (toExpr s)) fun root => do
          withLocalDeclD `ordered (mkApp (mkConst ``SwapOrder) χ) fun ordered => do
            let args := #[χ, bad, lower, root, ordered]
            let val := mkApp assignment χ
            let (formula, sat) ← declareCoverage (name ++ `formula) args val
              (deriveClause χ bad lower root ordered r s) input.rows reasons 0 input.rows.size
            let _ ← theoremDecl (name ++ `covered)
              (← mkForallFVars args (satisfies val formula)) (← mkLambdaFVars args sat)
            logInfo m!"{name}: checked {input.rows.size} exact coloring clauses"

private def subsumes (ctx child : Expr) : Expr :=
  mkApp2 (mkConst ``Sat.Fmla.subsumes) ctx child

/-- Each leaf inherits the clause proof from the subsumption proof for its parent. -/
private partial def declareInputs (name formula : Name) (ctx root : Expr)
    (rows : Array (Array Int)) (start stop : Nat) : MetaM Unit := do
  if stop - start == 1 then
    let lits := rows[start]!
    let _ ← theoremDecl (name ++ `hyp) (clauseType ctx lits)
      (mkApp3 (mkConst ``Sat.Fmla.proof_of_subsumes) ctx (buildClause lits) root)
    return
  let left := mkConst (formula ++ `l)
  let right := mkConst (formula ++ `r)
  let lp ← theoremDecl (name ++ `left) (subsumes ctx left)
    (mkApp4 (mkConst ``Sat.Fmla.subsumes_left) ctx left right root)
  let rp ← theoremDecl (name ++ `right) (subsumes ctx right)
    (mkApp4 (mkConst ``Sat.Fmla.subsumes_right) ctx left right root)
  let pivot := start + (stop - start) / 2
  declareInputs (name ++ `l) (formula ++ `l) ctx lp rows start pivot
  declareInputs (name ++ `r) (formula ++ `r) ctx rp rows pivot stop

private def restriction (units : Array Nat) : MetaM Expr := do
  let unit (i : Nat) := one (buildClause #[Int.ofNat i])
  match units.toList with
  | [i] => return unit i
  | [i, j] => return parent (unit i) (unit j)
  | _ => throwError "expected one or two edge-color units"

private def prepareInputs (name base : Name) (rows : Array (Array Int))
    (units : Array Nat) : MetaM Unit := do
  let baseFormula := base ++ `formula
  let formula := mkConst baseFormula
  if units.isEmpty then
    let same := mkApp (mkConst ``Sat.Fmla.subsumes_self) formula
    declareInputs (name ++ `inputs) baseFormula formula same rows 0 rows.size
    return
  let rest ← restriction units
  let ctx ← formulaDecl (name ++ `formula) (parent formula rest)
  let self := mkApp (mkConst ``Sat.Fmla.subsumes_self) ctx
  let baseProof ← theoremDecl (name ++ `base) (subsumes ctx formula)
    (mkApp4 (mkConst ``Sat.Fmla.subsumes_left) ctx formula rest self)
  declareInputs (name ++ `inputs) baseFormula ctx baseProof rows 0 rows.size
  let restProof := mkApp4 (mkConst ``Sat.Fmla.subsumes_right) ctx formula rest self
  for j in [:units.size] do
    let lits := #[Int.ofNat units[j]!]
    let unitProof := if units.size == 1 then restProof else
      let split := if j == 0 then ``Sat.Fmla.subsumes_left else ``Sat.Fmla.subsumes_right
      mkApp4 (mkConst split) ctx (one (buildClause #[Int.ofNat units[0]!]))
        (one (buildClause #[Int.ofNat units[1]!])) restProof
    let _ ← theoremDecl (name ++ Name.num `unit j) (clauseType ctx lits)
      (mkApp3 (mkConst ``Sat.Fmla.proof_of_subsumes) ctx (buildClause lits) unitProof)

private partial def inputReferences (name : Name) (rows : Array (Array Int))
    (start stop : Nat) (db : HashMap Nat Clause) : HashMap Nat Clause :=
  if stop - start == 1 then
    let lits := rows[start]!
    db.insert (start + 1) { lits, expr := buildClause lits, proof := mkConst (name ++ `hyp) }
  else
    let pivot := start + (stop - start) / 2
    let db := inputReferences (name ++ `l) rows start pivot db
    inputReferences (name ++ `r) rows pivot stop db

private def clauseName (name : Name) (id : Nat) := name ++ Name.num `clause id

/-- Replay just the selected range. Earlier live clauses must be imported as checked theorems. -/
private def runBatch (name : Name) (rows : Array (Array Int)) (units : Array Nat)
    (proof : Array IntAction) (start stop : Nat) : MetaM Unit := do
  if start ≥ proof.size || stop ≤ start || stop > proof.size then
    throwError "invalid batch range [{start}, {stop}) of {proof.size}"
  let ctx := mkConst (name ++ `formula)
  let mut db := inputReferences (name ++ `inputs) rows 0 rows.size {}
  for j in [:units.size] do
    let lits := #[Int.ofNat units[j]!]
    db := db.insert (rows.size + j + 1)
      { lits, expr := buildClause lits, proof := mkConst (name ++ Name.num `unit j) }
  let mut lastUse : HashMap Nat Nat := {}
  for index in [start:proof.size] do
    let hints : Array Nat := match proof[index]! with
      | .addRup _ _ hs | .addEmpty _ hs | .addRat _ _ _ hs _ => hs
      | .del _ => #[]
    for id in hints do
      lastUse := lastUse.insert id index
  let mut declared : Nat := 0
  for index in [:stop] do
    let (id, lits, hints) ← match proof[index]! with
      | .del ids =>
          db := ids.foldl (·.erase ·) db
          continue
      | .addRup id lits hs => pure (id, lits, hs)
      | .addEmpty id hs => pure (id, #[], hs)
      | .addRat id lits _ hs rat =>
          if rat.isEmpty then pure (id, lits, hs) else throwError "non-RUP action {id}"
    let last := lastUse[id]?.getD 0
    if index < start then
      if last ≥ start then
        let proof := mkConst (clauseName name id)
        db := db.insert id { lits, expr := buildClause lits, proof }
      continue
    if !lits.isEmpty && last ≤ index then continue
    let clause := buildClause lits
    let result ← match proofStep db lits hints ctx with
      | .ok result => pure result
      | .error error => throwError "{name}: LRAT step {id}: {error}"
    let type := clauseType ctx lits
    if lits.isEmpty then
      unless index + 1 == proof.size do throwError "unexpected early contradiction"
      let _ ← theoremDecl name type result
      logInfo m!"{name}: contradiction at action {(index + 1 : Nat)}, {declared} intermediate declarations"
      return
    let fact ← theoremDecl (clauseName name id) type result
    declared := declared + 1
    db := db.insert id { lits, expr := clause, proof := fact }
  if stop == proof.size then throwError "missing contradiction"
  logInfo m!"{name}: checked batch [{start}, {stop}), {declared} intermediate declarations"

private def inputText (source : Syntax) (expected : Nat) : TermElabM String := do
  let .lit (.strVal contents) ← Term.elabTermEnsuringType source (mkConst ``String)
    | throwErrorAt source "expected literal evidence"
  unless ColoringCertificates.fingerprint contents == expected.toUInt64 do
    throwErrorAt source "evidence fingerprint mismatch"
  return contents

private def unitIds (units : Array (TSyntax `num)) (numVars : Nat) : MetaM (Array Nat) := do
  let ids := units.map (·.getNat)
  unless ids.all (fun id => 0 < id && id ≤ numVars) do throwError "invalid unit variable"
  return ids

/-- Check the coloring valuation and compile the unrestricted formula as an importable constant. -/
elab "five_leaf_formula " name:ident r:num s:num digest:num source:term : command =>
  liftTermElabM do
    let name := (← getCurrNamespace) ++ name.getId
    let input ← parseFormula (← inputText source digest.getNat)
    prepareFormula name r.getNat s.getNat input

/-- Introduce the assumption clauses for the formula with its exact edge restrictions. -/
elab "five_leaf_inputs " name:ident base:ident "[" units:num,* "]" digest:num
    source:term : command =>
  liftTermElabM do
    let ns ← getCurrNamespace
    let input ← parseFormula (← inputText source digest.getNat)
    prepareInputs (ns ++ name.getId) (ns ++ base.getId) input.rows
      (← unitIds units.getElems input.numVars)

/-- Compile one range of an audited, trimmed binary LRAT trace. -/
elab "five_leaf_batch " name:ident "[" units:num,* "]" start:num stop:num
    cnfDigest:num cnf:term " trace " proofDigest:num proof:term : command =>
  liftTermElabM do
    let name := (← getCurrNamespace) ++ name.getId
    let input ← parseFormula (← inputText cnf cnfDigest.getNat)
    let json ← Lean.ofExcept (Json.parse (← inputText proof proofDigest.getNat))
    let encoded ← Lean.ofExcept ((json.getObjVal? "lrat").bind Json.getStr?)
    let bytes ← Lean.ofExcept (decode encoded)
    let steps ← Lean.ofExcept (parseLRATProof bytes)
    runBatch name input.rows (← unitIds units.getElems input.numVars)
      steps start.getNat stop.getNat

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Replay
