/- GID: D5/S3/Analytic/Polynomial/DencilEndpointPackedBatch
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree75.degree_75_checked
   digest: Replay a contiguous endpoint batch using the shortened midpoint recurrence. -/
import D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay
import D5.S3.Analytic.Polynomial.DencilRightCertificate

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open private readCoeff readCoeff_eq_getD read_tabulate splitRow_matches
  from D5.S3.Analytic.Polynomial.DencilEndpointCoefficients
open private parameterRow checkRow_leaf checkRow_split checkRow_replace all_cons
  quoteRow quoteInt quotePair proveEq
  from D5.S3.Analytic.Polynomial.DencilEndpointReplay
open private PackedEndpointTables PackedEndpointTables.mk
  tabulate_size rowNonneg_of_entries nonnegativeEntries
  endpointBatch_of_tables weightsAt mapBernsteinRow fastRow_of_map parameterRow_fast
  shareTable checkAux readTable readArray readInt readTerm
  from D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay

open Lean Meta Elab Tactic

open private midpointRows midpointRows_eq length_midpointRows
  from D5.S3.Analytic.Polynomial.DencilRightCertificate

private def shortSplit (d : ℕ) (row : Array ℤ) : Array ℤ × Array ℤ :=
  let children := midpointRows d row.toList
  (children.1.toArray, children.2.toArray)

private theorem splitRow_of_short {d : ℕ} {row : Array ℤ} {children : Array ℤ × Array ℤ}
    (hsize : row.size = d + 1)
    (h : shortSplit d row = children) : splitRow d row = children := by
  rw [← h]
  have hlen : row.toList.length = d + 1 := by simpa using hsize
  have hm := splitRow_matches (d := d) (row := row) (fun _ _ ↦ rfl)
  have left (i : ℕ) (hi : i < d + 1) :
      readCoeff (splitRow d row).1 i = readCoeff (shortSplit d row).1 i := by
    rw [hm.1 i (by omega)]
    exact (midpointRows_eq d row.toList hlen false (by omega)).symm
  have right (i : ℕ) (hi : i < d + 1) :
      readCoeff (splitRow d row).2 i = readCoeff (shortSplit d row).2 i := by
    rw [hm.2 i (by omega)]
    exact (midpointRows_eq d row.toList hlen true (by omega)).symm
  apply Prod.ext
  · apply Array.ext
    · simpa only [splitRow, shortSplit, tabulate_size, List.size_toArray] using
        (length_midpointRows d row.toList).1.symm
    · intro i hi hi'
      have hit : i < d + 1 := by simpa only [splitRow, tabulate_size] using hi
      simpa only [readCoeff_eq_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi', Option.getD_some] using left i hit
  · apply Array.ext
    · simpa only [splitRow, shortSplit, tabulate_size, List.size_toArray] using
        (length_midpointRows d row.toList).2.symm
    · intro i hi hi'
      have hit : i < d + 1 := by simpa only [splitRow, tabulate_size] using hi
      simpa only [readCoeff_eq_getD, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi', Option.getD_some] using right i hit

private meta def proveShortRow (d : ℕ) (degree : Expr) (fuel : ℕ) (row : Array ℤ)
    (literal : Expr) : MetaM Expr := do
  if rowNonneg d row then
    let h ← proveEq (mkApp (mkConst ``nonnegativeEntries) literal) (toExpr true)
    let leaf := mkApp3 (mkConst ``rowNonneg_of_entries) degree literal h
    return mkAppN (mkConst ``checkRow_leaf) #[degree, toExpr fuel, literal, leaf]
  let fuel + 1 := fuel | throwError "subdivision budget exhausted"
  let children := shortSplit d row
  let left := quoteRow children.1
  let right := quoteRow children.2
  let pair := quotePair children
  let size := mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``Int) literal
  let hSize ← proveEq size (toExpr (d + 1))
  let hScan ← proveEq (mkApp2 (mkConst ``shortSplit) degree literal) pair
  let checked := mkAppN (mkConst ``splitRow_of_short) #[degree, literal, pair, hSize, hScan]
  let hl ← proveShortRow d degree fuel children.1 left
  let hr ← proveShortRow d degree fuel children.2 right
  return mkAppN (mkConst ``checkRow_split)
    #[degree, toExpr fuel, literal, left, right, checked, hl, hr]

private meta def replayShortBatch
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
      let hMapped ← proveEq (mkApp3 (mkConst ``mapBernsteinRow)
        denExpr weightsExpr columnsExpr) expr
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



/-- Check a contiguous set of parameter rows against the verified degree tables. -/
elab "dencil_packed_short_batch " table:ident n:num fuel:num start:num count:num : tactic => do
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo table
  liftMetaTactic1 fun goal => do
    let value := (← getConstInfoDefn name).value
    let proof ← replayShortBatch value n.getNat fuel.getNat start.getNat count.getNat
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      throwError "expected the specified Dencil endpoint batch"
    goal.assign proof
    return none

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
