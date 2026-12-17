/- GID: D5/S3/Analytic/Polynomial/DencilEndpointStagedBatch
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree27.degree_27_checked
   digest: Replay endpoint batches using separately checked weights and Bernstein entries. -/
import D5.S3.Analytic.Polynomial.DencilEndpointEntryBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open Lean Meta Elab Tactic

open private bernsteinEntry bernstein_cons from D5.S3.Analytic.Polynomial.DencilEndpointEntryBatch
open private replayPackedTables from D5.S3.Analytic.Polynomial.DencilEndpointPackedReplay
open private proveShortRow from D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch

private def weightFromTerm (i : ℕ) (term : Array ℤ × Array ℤ) : ℤ :=
  readCoeff term.1 i

private def linearWeights (i : ℕ) (terms : Array (Array ℤ × Array ℤ)) : Array ℤ :=
  (terms.toList.map (weightFromTerm i)).toArray

private theorem weightsAt_of_linear {n i : ℕ}
    {terms : Array (Array ℤ × Array ℤ)} {weights : Array ℤ}
    (hsize : terms.size = n - 1) (hw : linearWeights i terms = weights) :
    weightsAt n i terms = weights := by
  rw [← hw]
  unfold weightsAt tabulate linearWeights
  apply congrArg List.toArray
  apply List.ext_getElem
  · simp [← hsize]
  · intro k _ hk
    have ht : k < terms.size := by simpa only [List.length_map, Array.length_toList] using hk
    simp only [List.getElem_map, List.getElem_range]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
    rfl

private theorem weights_cons {i : ℕ} {term : Array ℤ × Array ℤ}
    {terms : List (Array ℤ × Array ℤ)} {weight : ℤ} {weights : List ℤ}
    (h : weightFromTerm i term = weight)
    (hs : terms.map (weightFromTerm i) = weights) :
    (term :: terms).map (weightFromTerm i) = weight :: weights :=
  congrArg₂ List.cons h hs

private theorem linearWeights_of_map {i : ℕ} {table : Array (Array ℤ × Array ℤ)}
    {terms : List (Array ℤ × Array ℤ)} {weights : List ℤ}
    (ht : table = Array.mk terms) (h : terms.map (weightFromTerm i) = weights) :
    linearWeights i table = Array.mk weights := by
  rw [ht]
  exact congrArg Array.mk h

-- Check each coefficient read, then assemble the weight row using the
-- checked aliases for the original terms.
private meta def proveStagedWeights (i terms hTerms weights : Expr)
    (entries : Array Expr) (values : Array ℤ) : MetaM Expr := do
  let termType := toTypeExpr (Array ℤ × Array ℤ)
  let intType := mkConst ``Int
  let listNil := mkConst ``List.nil [.zero]
  let listCons := mkConst ``List.cons [.zero]
  let mut tailTerms := mkApp listNil termType
  let mut tailWeights := mkApp listNil intType
  let mut proof ← mkEqRefl tailWeights
  for (entry, value) in (entries.toList.zip values.toList).reverse do
    let literal := quoteInt value
    let h ← proveEq (mkApp2 (mkConst ``weightFromTerm) i entry) literal
    proof := mkAppN (mkConst ``weights_cons)
      #[i, entry, tailTerms, literal, tailWeights, h, proof]
    tailTerms := mkApp3 listCons termType entry tailTerms
    tailWeights := mkApp3 listCons intType literal tailWeights
  let statement ← mkEq (mkApp2 (mkConst ``linearWeights) i terms) weights
  checkAux statement <|
    mkAppN (mkConst ``linearWeights_of_map) #[i, terms, tailTerms, tailWeights, hTerms, proof]


-- Name each column once so the entry equalities and their list proof share it.
private meta def proveSharedBernsteinEntries (denominator weights columns : Expr)
    (columnConstants : Array Expr) (row : Array ℤ) : MetaM Expr := do
  let intType := mkConst ``Int
  let listNil := mkConst ``List.nil [.zero]
  let listCons := mkConst ``List.cons [.zero]
  let mut tailColumns := mkApp listNil rowType
  let mut tailRow := mkApp listNil intType
  let mut proof ← mkEqRefl (quoteRow #[])
  for (column, entry) in (columnConstants.toList.zip row.toList).reverse do
    let result := quoteInt entry
    let he ← proveEq (mkApp3 (mkConst ``bernsteinEntry) denominator weights column) result
    proof := mkAppN (mkConst ``bernstein_cons)
      #[denominator, weights, column, tailColumns, result, tailRow, he, proof]
    tailColumns := mkApp3 listCons rowType column tailColumns
    tailRow := mkApp3 listCons intType result tailRow
  let statement ← mkEq (mkApp3 (mkConst ``mapBernsteinRow) denominator weights columns)
    (quoteRow row)
  checkAux statement proof

private meta def replayStagedBatch
    (value : Expr) (n fuel width batchSize : ℕ) : MetaM Expr := do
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
  let termEntries ← readTable termsExpr (readArray some)
  -- Verify the aliases against the coefficient table once. The
  -- row proofs can then reference names without embedding the arrays.
  let termType := toTypeExpr (Array ℤ × Array ℤ)
  let termConstants ← termEntries.mapM (shareTable `weightTerm)
  let termsLiteral := quoteArray termType id termConstants
  let hTerms ← proveEq termsExpr termsLiteral
  let some terms := termEntries.mapM readTerm
    | throwError "expected literal checked terms"
  let termsSize := mkApp2 (mkConst ``Array.size [.zero]) (toTypeExpr (Array ℤ × Array ℤ)) termsExpr
  let hTermsSize ← proveEq termsSize (toExpr (n - 1))
  let columns ← readTable columnsExpr (readArray (readArray readInt))
  let columnConstants ← columns.mapM fun column => shareTable `bernsteinColumn (quoteRow column)
  let columnCount := mkApp2 (mkConst ``Array.size [.zero]) (toTypeExpr (Array ℤ)) columnsExpr
  let hColumnSize ← proveEq columnCount (toExpr (d + 1))
  let hn ← mkDecideProof (← mkAppM ``LE.le #[toExpr 3, nExpr])
  let predicate ← shareTable `rowPredicate <| mkLambda `i .default (mkConst ``Nat) <|
    mkApp3 (mkConst ``checkRow) degree (toExpr fuel)
      (mkApp4 (mkConst ``parameterRow) nExpr (.bvar 0) squareExpr termsExpr)
  let batch := fun start count ↦ mkAppN (mkConst ``endpointBatch)
    #[nExpr, toExpr fuel, toExpr start, toExpr count]
  let mut start := 0
  let mut complete ← proveEq (batch 0 0) (toExpr true)
  while start < width do
    let count := min batchSize (width - start)
    let mut indexes : List ℕ := []
    let mut proof ← mkEqRefl (toExpr true)
    for i in (List.range' start count).reverse do
      let iExpr := toExpr i
      let weights := weightsAt n i terms
      let weightsExpr ← shareTable `weightRow (quoteRow weights)
      let hWeights ← profileitM Exception "Replay weights" (← getOptions) do
        let hMapped ← proveStagedWeights iExpr termsExpr hTerms weightsExpr termConstants weights
        return mkAppN (mkConst ``weightsAt_of_linear)
          #[nExpr, iExpr, termsExpr, weightsExpr, hTermsSize, hMapped]
      let denominator := (square.getD i 0) * d.factorial
      let denExpr := quoteInt denominator
      let row := mapBernsteinRow denominator weights columns
      let expr := quoteRow row
      let hRow ← profileitM Exception "Replay Bernstein row" (← getOptions) do
        let squareEntry := mkApp2 (mkConst ``readCoeff) squareExpr iExpr
        let scaledDen := mkApp2 (mkConst ``Int.mul) squareEntry (quoteInt d.factorial)
        let hDen ← proveEq scaledDen denExpr
        let hMapped ← proveSharedBernsteinEntries denExpr weightsExpr columnsExpr columnConstants row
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
    let next := mkAppN (mkConst ``endpointBatch_of_tables)
      #[nExpr, toExpr fuel, toExpr start, toExpr count, squareExpr, termsExpr, sq, ht, proof]
    let joined := mkAppN (mkConst ``endpointBatch_append)
      #[nExpr, toExpr fuel, toExpr 0, toExpr start, toExpr count, complete, next]
    start := start + count
    complete ← checkAux (← mkEq (batch 0 start) (toExpr true)) joined
  return complete

/-- Check every endpoint row with the original fuel and contiguous batches of at most twelve. -/
elab "dencil_staged_check " n:num fuel:num : tactic => do
  liftMetaTactic1 fun goal => do
    let degree := n.getNat
    let depth := fuel.getNat
    let tables ← replayPackedTables degree
    let rows ← replayStagedBatch tables degree depth (2 * degree - 1) 12
    let proof := mkAppN (mkConst ``endpointBatch_complete) #[toExpr degree, toExpr depth, rows]
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      throwError "expected the specified complete Dencil endpoint check"
    goal.assign proof
    return none

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
