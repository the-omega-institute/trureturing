/- GID: D5/S3/Analytic/Polynomial/DencilEndpointEntryBatch
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite69.endpoint_minimum_degree_69; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree69.degree_69_checked
   digest: Replay endpoint batches by checking each Bernstein entry separately. -/
import D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open Lean Meta Elab Tactic

open private proveShortRow from D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch
open private dot from D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay

private def bernsteinEntry (denominator : ℤ) (weights column : Array ℤ) : ℤ :=
  2500 * dot weights column - denominator

private theorem bernstein_cons {denominator : ℤ} {weights column : Array ℤ}
    {columns : List (Array ℤ)} {entry : ℤ} {row : List ℤ}
    (he : bernsteinEntry denominator weights column = entry)
    (hr : mapBernsteinRow denominator weights columns.toArray = row.toArray) :
    mapBernsteinRow denominator weights (column :: columns).toArray = (entry :: row).toArray := by
  have htail := congrArg Array.toList hr
  change List.map (bernsteinEntry denominator weights) columns = row at htail
  change ((column :: columns).map (bernsteinEntry denominator weights)).toArray = _
  rw [List.map_cons, he, htail]

-- Check each integer equality in an auxiliary theorem before combining the row.
private meta def proveBernsteinEntries (denominator : Expr) (weights : Expr)
    (columns : Array (Array ℤ)) (columnsExpr : Expr) (row : Array ℤ) : MetaM Expr := do
  let intType := mkConst ``Int
  let listNil := mkConst ``List.nil [.zero]
  let listCons := mkConst ``List.cons [.zero]
  let mut tailColumns := mkApp listNil rowType
  let mut tailRow := mkApp listNil intType
  let mut proof ← mkEqRefl (quoteRow #[])
  for (column, entry) in (columns.toList.zip row.toList).reverse do
    let ce := quoteRow column
    let ee := quoteInt entry
    let he ← proveEq (mkApp3 (mkConst ``bernsteinEntry) denominator weights ce) ee
    proof := mkAppN (mkConst ``bernstein_cons)
      #[denominator, weights, ce, tailColumns, ee, tailRow, he, proof]
    tailColumns := mkApp3 listCons rowType ce tailColumns
    tailRow := mkApp3 listCons intType ee tailRow
  let statement ← mkEq (mkApp3 (mkConst ``mapBernsteinRow) denominator weights columnsExpr)
    (quoteRow row)
  checkAux statement proof

private meta def replayEntryBatch
    (value : Expr) (n fuel start count : ℕ) : MetaM Expr := do
  let nExpr := toExpr n
  let d := n - 3
  let degree := toExpr d
  unless value.getAppFn.isConstOf ``PackedEndpointTables.mk do
    throwError "expected a definition produced by dencil_endpoint_replay_tables"
  let #[tableDegree, squareExpr, termsExpr, columnsExpr, sq, ht, hColumns] := value.getAppArgs
    | throwError "expected a definition produced by dencil_endpoint_replay_tables"
  unless tableDegree == nExpr do
    throwError "degree does not match the checked tables"
  let square ← readTable squareExpr (readArray readInt)
  let terms ← readTable termsExpr (readArray readTerm)
  let columns ← readTable columnsExpr (readArray (readArray readInt))
  let columnCount := mkApp2 (mkConst ``Array.size [.zero]) (toTypeExpr (Array ℤ)) columnsExpr
  let hColumnSize ← proveEq columnCount (toExpr (d + 1))
  let hn ← mkDecideProof (← mkAppM ``LE.le #[toExpr 3, nExpr])
  let predicate ← shareTable `rowPredicate <| mkLambda `i .default (mkConst ``Nat) <|
    mkApp3 (mkConst ``checkRow) degree (toExpr fuel)
      (mkApp4 (mkConst ``parameterRow) nExpr (.bvar 0) squareExpr termsExpr)
  let mut indexes : List ℕ := []
  let mut proof ← mkEqRefl (toExpr true)
  for i in (List.range' start count).reverse do
    let iExpr := toExpr i
    let weights := weightsAt n i terms
    let weightsExpr := quoteRow weights
    let hWeights ← profileitM Exception "Replay weights" (← getOptions) <|
      proveEq (mkApp3 (mkConst ``weightsAt) nExpr iExpr termsExpr) weightsExpr
    let denominator := (square.getD i 0) * d.factorial
    let denExpr := quoteInt denominator
    let row := mapBernsteinRow denominator weights columns
    let expr := quoteRow row
    let hRow ← profileitM Exception "Replay Bernstein row" (← getOptions) do
      let squareEntry := mkApp2 (mkConst ``readCoeff) squareExpr iExpr
      let scaledDen := mkApp2 (mkConst ``Int.mul) squareEntry (quoteInt d.factorial)
      let hDen ← proveEq scaledDen denExpr
      let hMapped ← proveBernsteinEntries denExpr weightsExpr columns columnsExpr row
      return mkAppN (mkConst ``fastRow_of_map)
        #[nExpr, iExpr, squareExpr, weightsExpr, expr, columnsExpr, denExpr,
          hColumnSize, hDen, hMapped]
    let source := mkApp4 (mkConst ``parameterRow) nExpr iExpr squareExpr termsExpr
    let eq := mkAppN (mkConst ``parameterRow_fast)
      #[nExpr, iExpr, squareExpr, weightsExpr, expr, termsExpr, columnsExpr, hn,
        hWeights, hColumns, hRow]
    let checked ← profileitM Exception "Replay subdivision" (← getOptions) <|
      proveShortRow d degree fuel row expr
    let rowStatement := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool)
      (mkApp predicate iExpr) (toExpr true)
    let rowProof ← checkAux rowStatement <| mkAppN (mkConst ``checkRow_replace)
      #[degree, toExpr fuel, source, expr, eq, checked]
    let allProof := mkAppN (mkConst ``all_cons)
      #[toExpr i, toExpr indexes, predicate, rowProof, proof]
    indexes := i :: indexes
    let allStatement := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool)
      (mkApp3 (mkConst ``List.all [.zero]) (mkConst ``Nat) (toExpr indexes) predicate) (toExpr true)
    proof ← checkAux allStatement allProof
  return mkAppN (mkConst ``endpointBatch_of_tables)
    #[nExpr, toExpr fuel, toExpr start, toExpr count, squareExpr, termsExpr, sq, ht, proof]

/-- Check parameter rows with one kernel equality per Bernstein entry. -/
elab "dencil_packed_entry_batch " table:ident n:num fuel:num start:num count:num : tactic => do
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo table
  liftMetaTactic1 fun goal => do
    let value := (← getConstInfoDefn name).value
    let proof ← replayEntryBatch value n.getNat fuel.getNat start.getNat count.getNat
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      throwError "expected the specified Dencil endpoint batch"
    goal.assign proof
    return none

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
