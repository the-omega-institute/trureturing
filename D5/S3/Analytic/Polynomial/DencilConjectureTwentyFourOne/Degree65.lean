/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree65
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree65.degree_65_checked
   digest: Discharge the degree-65 checker obligation for Dencil Conjecture 24.1. -/
import D5.S3.Analytic.Polynomial.DencilEndpointEntryBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open Lean Meta Elab Tactic

open private proveBernsteinEntries from D5.S3.Analytic.Polynomial.DencilEndpointEntryBatch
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

private meta def replayDegree65Batch
    (value : Expr) (fuel start count : ℕ) : MetaM Expr := do
  let n := 65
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
  -- Verify the aliases against the coefficient table once per batch. The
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

/-- Check a degree-65 batch with a kernel equality for each weight and Bernstein entry. -/
elab "dencil_degree65_batch " table:ident fuel:num start:num count:num : tactic => do
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo table
  liftMetaTactic1 fun goal => do
    let value := (← getConstInfoDefn name).value
    let proof ← replayDegree65Batch value fuel.getNat start.getNat count.getNat
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      throwError "expected the specified Dencil endpoint batch"
    goal.assign proof
    return none


section

set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Building the packed tables and replaying the row certificates use large kernel reductions.

private noncomputable def degree65Tables : PackedEndpointTables 65 := by
  dencil_packed_tables 65

private theorem batch_1_checked : endpointBatch 65 8 0 12 = true := by
  dencil_degree65_batch degree65Tables 8 0 12

private theorem batch_2_checked : endpointBatch 65 8 12 12 = true := by
  dencil_degree65_batch degree65Tables 8 12 12

private theorem batch_3_checked : endpointBatch 65 8 24 12 = true := by
  dencil_degree65_batch degree65Tables 8 24 12

private theorem batch_4_checked : endpointBatch 65 8 36 12 = true := by
  dencil_degree65_batch degree65Tables 8 36 12

private theorem batch_5_checked : endpointBatch 65 8 48 12 = true := by
  dencil_degree65_batch degree65Tables 8 48 12

private theorem batch_6_checked : endpointBatch 65 8 60 12 = true := by
  dencil_degree65_batch degree65Tables 8 60 12

private theorem batch_7_checked : endpointBatch 65 8 72 12 = true := by
  dencil_degree65_batch degree65Tables 8 72 12

private theorem batch_8_checked : endpointBatch 65 8 84 12 = true := by
  dencil_degree65_batch degree65Tables 8 84 12

private theorem batch_9_checked : endpointBatch 65 8 96 12 = true := by
  dencil_degree65_batch degree65Tables 8 96 12

private theorem batch_10_checked : endpointBatch 65 8 108 12 = true := by
  dencil_degree65_batch degree65Tables 8 108 12

private theorem batch_11_checked : endpointBatch 65 8 120 9 = true := by
  dencil_degree65_batch degree65Tables 8 120 9

end

theorem degree_65_checked : checkEndpointMinimum 65 8 = true := by
  apply endpointBatch_complete
  have rows0To23 := endpointBatch_append 65 8 0 12 12 batch_1_checked batch_2_checked
  have rows24To47 := endpointBatch_append 65 8 24 12 12 batch_3_checked batch_4_checked
  have rows48To71 := endpointBatch_append 65 8 48 12 12 batch_5_checked batch_6_checked
  have rows72To95 := endpointBatch_append 65 8 72 12 12 batch_7_checked batch_8_checked
  have rows96To119 := endpointBatch_append 65 8 96 12 12 batch_9_checked batch_10_checked
  have rows0To47 := endpointBatch_append 65 8 0 24 24 rows0To23 rows24To47
  have rows48To95 := endpointBatch_append 65 8 48 24 24 rows48To71 rows72To95
  have rows96To128 := endpointBatch_append 65 8 96 24 9 rows96To119 batch_11_checked
  have rows0To95 := endpointBatch_append 65 8 0 48 48 rows0To47 rows48To95
  exact endpointBatch_append 65 8 0 96 33 rows0To95 rows96To128

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
