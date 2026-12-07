/- GID: D5/S3/Analytic/Polynomial/DencilEndpointPackedReplay
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree25.degree_25_checked
   digest: Verify shared dense endpoint tables and contiguous Bernstein row batches using kernel equations. -/
import D5.S3.Analytic.Polynomial.DencilEndpointPackedLag
import Mathlib.Data.List.Iterate

open Finset

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open private dotCoeffs from D5.S3.Analytic.Polynomial.DencilEndpointCoefficients

private def dot (xs ys : Array ℤ) : ℤ :=
  dotCoeffs xs.toList ys.toList

private theorem dotCoeffs_eq_sum_zipWith (xs ys : List ℤ) :
    dotCoeffs xs ys = (xs.zipWith (· * ·) ys).sum := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [dotCoeffs, List.zipWith_cons_cons, List.sum_cons, ih]

private theorem dot_tabulate (count : ℕ) (f g : ℕ → ℤ) :
    dot (tabulate count f) (tabulate count g) = sumRange (fun i ↦ f i * g i) count := by
  unfold dot tabulate
  simp only [dotCoeffs_eq_sum_zipWith, List.zipWith_map, List.zipWith_self]
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.range_succ, List.map_append, List.sum_append, sumRange, ih]
    simp

def weightsAt (n i : ℕ) (terms : Array (Array ℤ × Array ℤ)) : Array ℤ :=
  tabulate (n - 1) fun k ↦ readCoeff (terms.getD k (#[], #[])).1 i

private def transformFactor (n j h : ℕ) : ℤ :=
  (Nat.fast_choose j h : ℤ) * (((n - 3).factorial / Nat.fast_choose (n - 3) h : ℕ) : ℤ)

private def bernsteinColumn (n j : ℕ) (terms : Array (Array ℤ × Array ℤ)) : Array ℤ :=
  tabulate (n - 1) fun k ↦
    sumRange (fun h ↦ readCoeff (terms.getD k (#[], #[])).2 (h + 1) * transformFactor n j h)
      (n - 2)

private def chebyshevRows (n : ℕ) (terms : Array (Array ℤ × Array ℤ)) : Array (Array ℤ) :=
  tabulate (n - 1) fun k ↦
    tabulate (n - 2) fun h ↦ readCoeff (terms.getD k (#[], #[])).2 (h + 1)

private def transformRow (n j : ℕ) : Array ℤ := tabulate (n - 2) (transformFactor n j)

private def dotColumn (rows : Array (Array ℤ)) (factor : Array ℤ) : Array ℤ :=
  (rows.toList.map fun row ↦ dot row factor).toArray

private theorem bernsteinColumn_eq {n j : ℕ} {terms : Array (Array ℤ × Array ℤ)}
    {rows : Array (Array ℤ)} {factor column : Array ℤ}
    (hrows : chebyshevRows n terms = rows) (hfactor : transformRow n j = factor)
    (hcolumn : dotColumn rows factor = column) : bernsteinColumn n j terms = column := by
  rw [← hcolumn, ← hrows, ← hfactor]
  unfold bernsteinColumn dotColumn chebyshevRows tabulate
  apply congrArg List.toArray
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  exact (dot_tabulate (n - 2) _ _).symm

private def bernsteinColumns (n : ℕ) (terms : Array (Array ℤ × Array ℤ)) : Array (Array ℤ) :=
  tabulate (n - 3 + 1) fun j ↦ bernsteinColumn n j terms

private def fastRow (n i : ℕ) (square weights : Array ℤ) (columns : Array (Array ℤ)) : Array ℤ :=
  tabulate (n - 3 + 1) fun j ↦
    2500 * dot weights (columns.getD j #[]) - readCoeff square i * (n - 3).factorial

private theorem bernsteinEntry_eq {n i j : ℕ} (hn : 3 ≤ n)
    (square : Array ℤ) (terms : Array (Array ℤ × Array ℤ)) :
    marginBernstein n (n - 3).factorial (marginCoefficients n i square terms) j =
      2500 * dot (weightsAt n i terms) (bernsteinColumn n j terms) -
        readCoeff square i * (n - 3).factorial := by
  let w : ℕ → ℤ := fun k ↦ readCoeff (terms.getD k (#[], #[])).1 i
  let c : ℕ → ℕ → ℤ := fun h k ↦ readCoeff (terms.getD k (#[], #[])).2 (h + 1)
  let b : ℕ → ℤ := transformFactor n j
  let den := readCoeff square i
  have hpower (h : ℕ) (hh : h < n - 2) :
      readCoeff (marginCoefficients n i square terms) h =
        2500 * (∑ k ∈ range (n - 1), w k * c h k) - (if h = 0 then den else 0) := by
    have hsum : (∑ k ∈ range (n - 1),
        let (weight, chebyshev) := terms.getD k (#[], #[])
        readCoeff weight i * readCoeff chebyshev (h + 1)) =
        ∑ k ∈ range (n - 1), w k * c h k := by
      apply sum_congr rfl
      intro k _
      dsimp [w, c]
    unfold marginCoefficients
    rw [read_tabulate _ hh, sumRange_eq, hsum]
    rfl
  have hlinear (h : ℕ) :
      (2500 * (∑ k ∈ range (n - 1), w k * c h k)) * b h =
        2500 * (∑ k ∈ range (n - 1), w k * (c h k * b h)) := by
    rw [mul_assoc, Finset.sum_mul]
    simp_rw [mul_assoc]
  have hconstant : (∑ h ∈ range (n - 2), (if h = 0 then den else 0) * b h) =
      den * (n - 3).factorial := by
    rw [Finset.sum_eq_single 0]
    · simp [b, transformFactor, ← Nat.choose_eq_fast_choose]
    · intro h _ hh
      simp [hh]
    · intro hh
      exact (hh (mem_range.mpr (by omega))).elim
  unfold marginBernstein weightsAt bernsteinColumn
  rw [dot_tabulate]
  simp only [sumRange_eq]
  change (∑ h ∈ range (n - 2), readCoeff (marginCoefficients n i square terms) h *
    (Nat.fast_choose j h : ℤ) * (((n - 3).factorial / Nat.fast_choose (n - 3) h : ℕ) : ℤ)) =
      2500 * (∑ k ∈ range (n - 1), w k * (∑ h ∈ range (n - 2), c h k * b h)) - den * (n - 3).factorial
  calc
    _ = ∑ h ∈ range (n - 2), (2500 * (∑ k ∈ range (n - 1), w k * c h k) -
        (if h = 0 then den else 0)) * b h := by
      apply sum_congr rfl
      intro h hh
      rw [hpower h (mem_range.mp hh)]
      simp only [b, transformFactor, mul_assoc]
    _ = 2500 * (∑ h ∈ range (n - 2), ∑ k ∈ range (n - 1), w k * (c h k * b h)) -
        (∑ h ∈ range (n - 2), (if h = 0 then den else 0) * b h) := by
      simp only [sub_mul, sum_sub_distrib, hlinear, ← mul_sum]
    _ = _ := by
      rw [hconstant, sum_comm]
      simp only [← mul_sum]

theorem parameterRow_fast {n i : ℕ} {square weights row : Array ℤ}
    {terms : Array (Array ℤ × Array ℤ)} {columns : Array (Array ℤ)} (hn : 3 ≤ n)
    (hw : weightsAt n i terms = weights) (hc : bernsteinColumns n terms = columns)
    (hr : fastRow n i square weights columns = row) : parameterRow n i square terms = row := by
  rw [← hr, ← hw, ← hc]
  unfold parameterRow fastRow tabulate
  apply congrArg List.toArray
  apply List.map_congr_left
  intro j hj
  rw [bernsteinColumns, get_tabulate _ _ (List.mem_range.mp hj), bernsteinEntry_eq hn]

open Lean Meta Elab Tactic

-- Store the large evaluated tables under auxiliary definitions. The same
-- kernel-checked data are used in each row statement and in the final proof.
meta def shareTable (kind : Name) (value : Expr) : MetaM Expr := do
  let name ← mkAuxDeclName (kind := kind)
  withOptions (Elab.async.set · false) do
    mkAuxDefinitionFor name value (compile := false)

meta def checkAux (statement proof : Expr) : MetaM Expr := do
  return mkConst (← withOptions (Elab.async.set · false) do mkAuxLemma [] statement proof)

private def adjacentRow (row : Array ℤ) : Array ℤ :=
  (row.toList.zipWith (· + ·) (row.toList.tail ++ [0])).toArray

private theorem adjacentRow_eq (row : Array ℤ) :
    adjacentRow row =
      tabulate row.size (fun i ↦ readCoeff row i + readCoeff row (i + 1)) := by
  unfold adjacentRow tabulate
  apply congrArg List.toArray
  apply List.ext_getElem
  · simp
    omega
  · intro i hi hi'
    simp only [List.length_map, List.length_range] at hi'
    have hrow : i < row.toList.length := by simpa using hi'
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, readCoeff]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrow, Option.getD_some]
    congr 1
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, List.getD_eq_getElem?_getD]
    have hlen : row.toList.tail.length = row.toList.length - 1 := List.length_tail
    by_cases hs : i + 1 < row.toList.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_tail,
        List.getElem?_eq_getElem hs, Option.getD_some]
    · rw [List.getElem?_append_right (by omega), show i - row.toList.tail.length = 0 by omega,
        List.getElem?_eq_none (by omega : row.toList.length ≤ i + 1)]
      rfl

theorem tabulate_size (width : ℕ) (f : ℕ → ℤ) : (tabulate width f).size = width := by
  simp [tabulate]

private def compactTriangle (row : Array ℤ) : ℕ → Array (Array ℤ)
  | 0 => #[row]
  | level + 1 =>
    let levels := compactTriangle row level
    levels.push (adjacentRow (levels.getD level #[]))

private theorem triangle_last_size (row : Array ℤ) (level : ℕ) :
    ((triangle row.size row level).getD level #[]).size = row.size := by
  cases level with
  | zero => rfl
  | succ level =>
    rw [triangle]
    have hsize := triangle_size row.size row level
    simp only [Array.getD_eq_getD_getElem?, ← hsize, Array.getElem?_push_size, Option.getD_some,
      tabulate_size]

private theorem compactTriangle_eq (row : Array ℤ) (level : ℕ) :
    compactTriangle row level = triangle row.size row level := by
  induction level with
  | zero => rfl
  | succ level ih =>
    rw [compactTriangle, triangle, ih, adjacentRow_eq, triangle_last_size]

private def compactSplit (d : ℕ) (row : Array ℤ) : Array ℤ × Array ℤ :=
  let levels := compactTriangle row d
  (tabulate (d + 1) fun i ↦ 2^(d - i) * readCoeff (levels.getD i #[]) 0,
   tabulate (d + 1) fun i ↦ 2^i * readCoeff (levels.getD (d - i) #[]) i)

private theorem splitRow_of_compact {d : ℕ} {row : Array ℤ} {children : Array ℤ × Array ℤ}
    (hsize : row.size = d + 1) (h : compactSplit d row = children) :
    splitRow d row = children := by
  rw [← h, compactSplit, compactTriangle_eq, hsize, splitRow]

/-- Read the explicit entries in order. The coefficient lookup pads with zero. -/
def nonnegativeEntries (row : Array ℤ) : Bool :=
  row.toList.all fun c ↦ decide (0 ≤ c)

theorem rowNonneg_of_entries {d : ℕ} {row : Array ℤ}
    (h : nonnegativeEntries row = true) : rowNonneg d row = true := by
  apply List.all_eq_true.mpr
  intro i _
  simp only [readCoeff, List.getD_eq_getElem?_getD]
  cases hi : row.toList[i]? with
  | none => decide
  | some x =>
    exact List.all_eq_true.mp h x (List.mem_of_getElem? hi)

private theorem compactTriangle_get {row : Array ℤ} {level d : ℕ} (h : level ≤ d) :
    (compactTriangle row d).getD level #[] = (adjacentRow^[level]) row := by
  rw [compactTriangle_eq, triangle_read_of_le h, ← compactTriangle_eq]
  induction level with
  | zero => rfl
  | succ level ih =>
    have hs : (compactTriangle row level).size = level + 1 := by
      rw [compactTriangle_eq]
      exact triangle_size _ _ _
    rw [compactTriangle, ← hs, Array.getD_eq_getD_getElem?, Array.getElem?_push_size,
      Option.getD_some]
    rw [hs, ih (by omega), Function.iterate_succ_apply']

private def scanSplit (d : ℕ) (row : Array ℤ) : Array ℤ × Array ℤ :=
  let levels := List.iterate adjacentRow row (d + 1)
  ((levels.mapIdx fun i level ↦ 2^(d - i) * readCoeff level 0).toArray,
   (levels.reverse.mapIdx fun i level ↦ 2^i * readCoeff level i).toArray)

private theorem scanSplit_eq (d : ℕ) (row : Array ℤ) :
    scanSplit d row = compactSplit d row := by
  unfold scanSplit compactSplit tabulate
  dsimp only
  apply Prod.ext
  · apply congrArg List.toArray
    apply List.ext_getElem
    · simp [List.length_iterate]
    · intro i hi _
      have h : i ≤ d := by simpa [List.length_iterate, Nat.lt_succ_iff] using hi
      simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range,
        List.getElem_iterate, compactTriangle_get h]
  · apply congrArg List.toArray
    apply List.ext_getElem
    · simp [List.length_iterate]
    · intro i _ _
      simp only [List.getElem_mapIdx, List.getElem_reverse, List.length_iterate,
        Nat.add_sub_cancel, List.getElem_iterate, List.getElem_map, List.getElem_range,
        compactTriangle_get (Nat.sub_le d i)]

private theorem splitRow_of_scan {d : ℕ} {row : Array ℤ} {children : Array ℤ × Array ℤ}
    (hsize : row.size = d + 1) (h : scanSplit d row = children) :
    splitRow d row = children := by
  apply splitRow_of_compact hsize
  rwa [← scanSplit_eq]

def mapBernsteinRow (denominator : ℤ) (weights : Array ℤ)
    (columns : Array (Array ℤ)) : Array ℤ :=
  (columns.toList.map fun column ↦ 2500 * dot weights column - denominator).toArray

theorem fastRow_of_map {n i : ℕ} {square weights row : Array ℤ}
    {columns : Array (Array ℤ)} {denominator : ℤ}
    (hsize : columns.size = n - 3 + 1)
    (hden : readCoeff square i * (n - 3).factorial = denominator)
    (hrow : mapBernsteinRow denominator weights columns = row) :
    fastRow n i square weights columns = row := by
  subst row denominator
  unfold fastRow mapBernsteinRow tabulate
  apply congrArg List.toArray
  apply List.ext_getElem
  · simpa using hsize.symm
  · intro j _ hj
    have hj' : j < columns.size := by simpa using hj
    simp only [List.getElem_map, List.getElem_range]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some]
    rfl

structure PackedEndpointTables (n : ℕ) where
  square : Array ℤ
  terms : Array (Array ℤ × Array ℤ)
  columns : Array (Array ℤ)
  square_eq : endpointDenominatorSquare n = square
  terms_eq : endpointTerms n = terms
  columns_eq : bernsteinColumns n terms = columns

def endpointBatch (n fuel start count : ℕ) : Bool :=
  (List.range' start count).all fun i ↦
    checkRow (n - 3) fuel (parameterRow n i (endpointDenominatorSquare n) (endpointTerms n))

theorem endpointBatch_append (n fuel start left right : ℕ)
    (hleft : endpointBatch n fuel start left = true)
    (hright : endpointBatch n fuel (start + left) right = true) :
    endpointBatch n fuel start (left + right) = true := by
  simp only [endpointBatch] at *
  rw [← List.range'_append_1, List.all_append, hleft, hright]
  rfl

theorem endpointBatch_complete {n fuel : ℕ}
    (h : endpointBatch n fuel 0 (2 * n - 1) = true) : checkEndpointMinimum n fuel = true := by
  simpa only [endpointBatch, checkEndpointMinimum, parameterRow, List.range_eq_range'] using h

theorem endpointBatch_of_tables {n fuel start count : ℕ} {square : Array ℤ}
    {terms : Array (Array ℤ × Array ℤ)}
    (hs : endpointDenominatorSquare n = square) (ht : endpointTerms n = terms)
    (h : ((List.range' start count).all fun i ↦
      checkRow (n - 3) fuel (parameterRow n i square terms)) = true) :
    endpointBatch n fuel start count = true := by
  simpa only [endpointBatch, hs, ht] using h

private meta def proveTableWith (type : Expr) (width : ℕ) (f : Expr)
    (valueAt : ℕ → Expr) (proveAt : ℕ → Expr → Expr → MetaM Expr) : MetaM Expr := do
  let cons := mkApp (mkConst ``List.cons [.zero]) type
  let mut values := mkApp (mkConst ``List.nil [.zero]) type
  let mut indexes : List ℕ := []
  let mut proof ← mkEqRefl values
  for i in (List.range width).reverse do
    let index := toExpr i
    let value := valueAt i
    let hi ← proveAt i (mkApp f index) value
    proof := mkAppN (mkConst ``map_cons_eq) #[type, f, index, toExpr indexes, value, values, hi, proof]
    values := mkApp2 cons value values
    indexes := i :: indexes
  let fullProof := mkAppN (mkConst ``tabulate_of_map) #[type, toExpr width, f, values, proof]
  let statement ← inferType fullProof
  return mkConst (← withOptions (Elab.async.set · false) do mkAuxLemma [] statement fullProof)

private theorem weight_eq {width n k : ℕ} {denominator lag weight : Array ℤ}
    {ratios normalized : Array (Array ℤ)} (hk : 0 < k)
    (hl : lagCoeffs width n (k + 1) denominator ratios normalized = lag)
    (hw : scaleCoeffs width ((k : ℤ) + 1) lag = weight) :
    weightCoeffs width n k denominator ratios normalized = weight := by
  simpa only [weightCoeffs, ite_eq_left hk, hl] using hw

private def ratioFactor (width n j : ℕ) : Array ℤ :=
  if j = 2 then constant width (n - 1 : ℕ) else normalizedCoeffs width n (j - 3)

private theorem ratio_eq {width n j : ℕ} {a b result : Array ℤ}
    (ha : mulLinear width 0 1 (scaleFactors width n j) = a)
    (hb : ratioFactor width n j = b)
    (hm : mulCoeffs width a b = result) :
    clearedRatioCoeffs width n j = result := by
  unfold ratioFactor at hb
  simpa only [clearedRatioCoeffs, ha, hb] using hm

private theorem normalized_eq {width n j : ℕ} {a b result : Array ℤ}
    (ha : mulLinear width 1 1 (mulLinear width 1 1 (scaleFactors width n j)) = a)
    (hb : normalizedCoeffs width n (j - 3) = b)
    (hm : mulCoeffs width a b = result) :
    clearedNormalizedCoeffs width n j = result := by
  simpa only [clearedNormalizedCoeffs, ha, hb] using hm

private theorem mulLinear_of_eq {width : ℕ} {c d : ℤ} {source input result : Array ℤ}
    (hinput : source = input) (hstep : mulLinear width c d input = result) :
    mulLinear width c d source = result := by
  rw [hinput, hstep]

private theorem mulLinear_twice_of_eq {width : ℕ} {source input result : Array ℤ}
    (hinput : source = input)
    (hstep : mulLinear width 1 1 (mulLinear width 1 1 input) = result) :
    mulLinear width 1 1 (mulLinear width 1 1 source) = result := by
  rw [hinput, hstep]

private theorem ratioFactor_of_normalized {width n j : ℕ} {row : Array ℤ} (hj : j ≠ 2)
    (hrow : normalizedCoeffs width n (j - 3) = row) :
    ratioFactor width n j = row := by
  simpa only [ratioFactor, ite_eq_right hj] using hrow

private theorem chebyshevPair_next {width k : ℕ} {previous current next : Array ℤ}
    (h : chebyshevPair width k = (previous, current))
    (hnext : subCoeffs width (mulLinear width (-2) 4 current) previous = next) :
    chebyshevPair width (k + 1) = (current, next) := by
  simp only [chebyshevPair, h, hnext]

private meta def quotePackedRow (row : PackedRow) : Expr :=
  mkApp3 (mkConst ``PackedRow.mk) (toExpr (PackedRow.length row)) (toExpr (PackedRow.bound row)) (quoteInt (PackedRow.value row))

private meta def provePackedMul (width : ℕ) (p q : Array ℤ) (pe qe : Expr) :
    MetaM (Array ℤ × Expr) := do
  let raw := mulRows q.toList p.toList
  let result := tabulate width (fun i ↦ raw.getD i 0)
  let base := 2 ^ ((rowMass p.toList * rowMass q.toList).log2 + 2)
  let r := .proj ``Array 0 (quoteRow raw.toArray)
  let check := mkAppN (mkConst ``packedProductCheck)
    #[toExpr base, .proj ``Array 0 pe, .proj ``Array 0 qe, r]
  let hp ← proveEq check (toExpr true)
  let h := mkAppN (mkConst ``mulCoeffs_of_packed) #[toExpr width, toExpr base, pe, qe, r, hp]
  let eq ← mkEq (mkApp3 (mkConst ``mulCoeffs) (toExpr width) pe qe) (quoteRow result)
  return (result, ← checkAux eq h)

private meta def quotePackedList (rows : List PackedRow) : Expr :=
  .proj ``Array 0 (quoteArray (mkConst ``PackedRow) quotePackedRow rows.toArray)

-- Propose balanced radix digits using the packed value already computed by the
-- checker. The row is accepted only by the kernel proof of packedLagCheck.
private meta def lagWitness (bits : ℕ) (packed : PackedRow) : Array ℤ := Id.run do
  let half := (1 : ℤ) <<< (bits - 1)
  let mut remaining := packed.value
  let mut row := #[]
  for _ in [:packed.length] do
    let next := (remaining + half) >>> bits
    row := row.push (remaining - (next <<< bits))
    remaining := next
  return row

private meta def replayPackedTables (n : ℕ) : MetaM Expr := do
  let width := 2 * n - 1
  let ne := toExpr n
  let w := toExpr width
  let pairType := toTypeExpr (Array ℤ × Array ℤ)
  let denominator := denominatorCoeffs width n
  let de ← shareTable `denominator (quoteRow denominator)
  let hDen ← proveEq (mkApp2 (mkConst ``denominatorCoeffs) w ne) de
  let mut ratios := #[]
  let mut normalized := #[]
  let mut ratioProofs := #[]
  let mut normProofs := #[]
  for j in [:n + 1] do
    let je := toExpr j
    let scale := scaleFactors width n j
    let scaleExpr := mkApp3 (mkConst ``scaleFactors) w ne je
    let scaleLit := quoteRow scale
    let hScale ← proveEq scaleExpr scaleLit
    let linearStep := fun (c d : ℤ) row ↦
      mkApp4 (mkConst ``mulLinear) w (quoteInt c) (quoteInt d) row
    let a := mulLinear width 0 1 scale
    let ae := quoteRow a
    let hLinear ← proveEq (linearStep 0 1 scaleLit) ae
    let ha := mkAppN (mkConst ``mulLinear_of_eq)
      #[w, quoteInt 0, quoteInt 1, scaleExpr, scaleLit, ae, hScale, hLinear]
    let norm := normalizedCoeffs width n (j - 3)
    let normE := quoteRow norm
    let hn ← proveEq (mkApp3 (mkConst ``normalizedCoeffs) w ne (toExpr (j - 3))) normE
    let b := if j = 2 then constant width (n - 1 : ℕ) else norm
    let be := quoteRow b
    let hb ← if j = 2 then
      proveEq (mkApp3 (mkConst ``ratioFactor) w ne je) be
    else do
      let hj ← mkDecideProof (← mkAppM ``Ne #[je, toExpr (2 : ℕ)])
      pure (mkAppN (mkConst ``ratioFactor_of_normalized) #[w, ne, je, be, hj, hn])
    let (ratio, hp) ← provePackedMul width a b ae be
    let hRatio ← checkAux
      (← mkEq (mkApp3 (mkConst ``clearedRatioCoeffs) w ne je) (quoteRow ratio))
      (mkAppN (mkConst ``ratio_eq) #[w, ne, je, ae, be, quoteRow ratio, ha, hb, hp])
    ratios := ratios.push ratio
    ratioProofs := ratioProofs.push hRatio
    let a := mulLinear width 1 1 (mulLinear width 1 1 scale)
    let ae := quoteRow a
    let hDouble ← proveEq (linearStep 1 1 (linearStep 1 1 scaleLit)) ae
    let ha := mkAppN (mkConst ``mulLinear_twice_of_eq)
      #[w, scaleExpr, scaleLit, ae, hScale, hDouble]
    let (norm, hp) ← provePackedMul width a norm ae normE
    let hNorm ← checkAux
      (← mkEq (mkApp3 (mkConst ``clearedNormalizedCoeffs) w ne je) (quoteRow norm))
      (mkAppN (mkConst ``normalized_eq) #[w, ne, je, ae, normE, quoteRow norm, ha, hn, hp])
    normalized := normalized.push norm
    normProofs := normProofs.push hNorm
  let re ← shareTable `ratios (quoteArray rowType quoteRow ratios)
  let nme ← shareTable `normalized (quoteArray rowType quoteRow normalized)
  let hRatios ← proveTableWith rowType (n + 1)
    (mkApp2 (mkConst ``clearedRatioCoeffs) w ne) (fun i ↦ quoteRow ratios[i]!)
    (fun i _ _ ↦ pure ratioProofs[i]!)
  let hNormalized ← proveTableWith rowType (n + 1)
    (mkApp2 (mkConst ``clearedNormalizedCoeffs) w ne) (fun i ↦ quoteRow normalized[i]!)
    (fun i _ _ ↦ pure normProofs[i]!)
  let (square, hSquare) ← provePackedMul width denominator denominator de de
  let se ← shareTable `square (quoteRow square)
  let sq ← checkAux (← mkEq (mkApp (mkConst ``endpointDenominatorSquare) ne) se)
    (mkAppN (mkConst ``endpointSquare_eq) #[ne, de, se, hDen, hSquare])
  let masses := (ratios ++ normalized).foldl
    (fun bound row ↦ max bound (rowMass row.toList)) (rowMass denominator.toList)
  let bound := (n + 2) * masses ^ 2
  let bits := bound.log2 + 2
  let base := 2 ^ bits
  let be := toExpr base
  let denEncoding := packedRow base denominator.toList
  let ratioEncodings := packInputs base ratios
  let normEncodings := packInputs base normalized
  let packedDen ← shareTable `packedDen (quotePackedRow denEncoding)
  let packedRatios ← shareTable `packedRatios (quotePackedList ratioEncodings)
  let packedNormalized ← shareTable `packedNormalized (quotePackedList normEncodings)
  let hd ← proveEq (mkApp2 (mkConst ``packedRow) be (.proj ``Array 0 de)) packedDen
  let hr ← proveEq (mkApp2 (mkConst ``packInputs) be re) packedRatios
  let hn ← proveEq (mkApp2 (mkConst ``packInputs) be nme) packedNormalized
  let mut terms := #[]
  let mut termProofs := #[]
  let pair := mkApp2 (mkConst ``Prod.mk [.zero, .zero]) rowType rowType
  let weightAt := fun k ↦ mkAppN (mkConst ``weightCoeffs) #[w, ne, k, de, re, nme]
  let chebPairAt := fun k ↦ mkApp2 (mkConst ``chebyshevPair) ne k
  let chebAt := fun k ↦ Expr.proj ``Prod 0 (chebPairAt k)
  let firstProjection := mkApp2 (mkConst ``Prod.fst [.zero, .zero]) rowType rowType
  let mut chebPair := chebyshevPair n 0
  let mut hChebPair ← proveEq (chebPairAt (toExpr (0 : ℕ))) (quotePair chebPair)
  for k in [:n - 1] do
    let ke := toExpr k
    let cheb := chebPair.1
    let hc ← mkAppM ``congrArg #[firstProjection, hChebPair]
    if k + 1 < n - 1 then
      let next := subCoeffs n (mulLinear n (-2) 4 chebPair.2) cheb
      let previous := quoteRow cheb
      let current := quoteRow chebPair.2
      let nextExpr := quoteRow next
      let hNext ← proveEq (mkApp3 (mkConst ``subCoeffs) ne
        (mkApp4 (mkConst ``mulLinear) ne (quoteInt (-2)) (quoteInt 4) current) previous) nextExpr
      hChebPair ← checkAux
        (← mkEq (chebPairAt (toExpr (k + 1))) (quotePair (chebPair.2, next)))
        (mkAppN (mkConst ``chebyshevPair_next)
          #[ne, ke, previous, current, nextExpr, hChebPair, hNext])
      chebPair := (chebPair.2, next)
    let (weight, hw) ← if k = 0 then
      let value := constant width 0
      pure (value, ← proveEq (weightAt ke) (quoteRow value))
    else do
      let lag := k + 1
      let raw := lagWitness bits (packedLag n lag denEncoding ratioEncodings normEncodings)
      let rawE := .proj ``Array 0 (quoteRow raw)
      let hCheck ← proveEq (mkAppN (mkConst ``packedLagCheck)
        #[be, ne, toExpr lag, packedDen, packedRatios, packedNormalized, rawE]) (toExpr true)
      let lagRow := tabulate width (fun i ↦ raw.getD i 0)
      let le := quoteRow lagRow
      let hLag ← checkAux (← mkEq (mkAppN (mkConst ``lagCoeffs)
        #[w, ne, toExpr lag, de, re, nme]) le)
        (mkAppN (mkConst ``lagCoeffs_of_packed)
          #[w, be, ne, toExpr lag, de, re, nme, rawE, packedDen, packedRatios,
            packedNormalized, hd, hr, hn, hCheck])
      let weight := scaleCoeffs width (Int.ofNat k + 1) lagRow
      let we := quoteRow weight
      let hk ← mkDecideProof (← mkAppM ``LT.lt #[toExpr 0, ke])
      let hScale ← proveEq (mkApp3 (mkConst ``scaleCoeffs) w (quoteInt (Int.ofNat k + 1)) le) we
      pure (weight, ← checkAux (← mkEq (weightAt ke) we)
        (mkAppN (mkConst ``weight_eq) #[w, ne, ke, de, le, we, re, nme, hk, hLag, hScale]))
    let term := (weight, cheb)
    let hTerm ← checkAux (← mkEq (mkApp2 pair (weightAt ke) (chebAt ke)) (quotePair term))
      (← mkAppM ``congrArg₂ #[pair, hw, hc])
    terms := terms.push term
    termProofs := termProofs.push hTerm
  let te ← shareTable `terms (quoteArray pairType quotePair terms)
  let termAt := mkLambda `k .default (mkConst ``Nat)
    (mkApp2 pair (weightAt (.bvar 0)) (chebAt (.bvar 0)))
  let hTerms ← proveTableWith pairType (n - 1) termAt
    (fun k ↦ quotePair terms[k]!) (fun k _ _ ↦ pure termProofs[k]!)
  let ht ← checkAux (← mkEq (mkApp (mkConst ``endpointTerms) ne) te)
    (mkAppN (mkConst ``endpointTerms_eq)
      #[ne, de, re, nme, te, hDen, hRatios, hNormalized, hTerms])
  let rows := chebyshevRows n terms
  let rowsE ← shareTable `chebyshevRows (quoteArray rowType quoteRow rows)
  let hRows ← proveEq (mkApp2 (mkConst ``chebyshevRows) ne te) rowsE
  let columns := bernsteinColumns n terms
  let cols ← shareTable `columns (quoteArray rowType quoteRow columns)
  let columnAt := mkLambda `j .default (mkConst ``Nat)
    (mkApp3 (mkConst ``bernsteinColumn) ne (.bvar 0) te)
  let hColumns ← proveTableWith rowType (n - 3 + 1) columnAt
    (fun j ↦ quoteRow columns[j]!) (fun j _ value ↦ do
      let je := toExpr j
      let factor := quoteRow (transformRow n j)
      let hf ← proveEq (mkApp2 (mkConst ``transformRow) ne je) factor
      let hc ← proveEq (mkApp2 (mkConst ``dotColumn) rowsE factor) value
      pure (mkAppN (mkConst ``bernsteinColumn_eq)
        #[ne, je, te, rowsE, factor, value, hRows, hf, hc]))
  let hColumns ← checkAux (← mkEq (mkApp2 (mkConst ``bernsteinColumns) ne te) cols) hColumns
  return mkAppN (mkConst ``PackedEndpointTables.mk)
    #[ne, se, te, cols, sq, ht, hColumns]

private meta def proveScanRow (d : ℕ) (degree : Expr) (fuel : ℕ) (row : Array ℤ)
    (literal : Expr) : MetaM Expr := do
  if rowNonneg d row then
    let h ← proveEq (mkApp (mkConst ``nonnegativeEntries) literal) (toExpr true)
    let leaf := mkApp3 (mkConst ``rowNonneg_of_entries) degree literal h
    return mkAppN (mkConst ``checkRow_leaf) #[degree, toExpr fuel, literal, leaf]
  let fuel + 1 := fuel | throwError "subdivision budget exhausted"
  let children := scanSplit d row
  let left := quoteRow children.1
  let right := quoteRow children.2
  let pair := quotePair children
  let size := mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``Int) literal
  let hSize ← proveEq size (toExpr (d + 1))
  let hScan ← proveEq (mkApp2 (mkConst ``scanSplit) degree literal) pair
  let checked := mkAppN (mkConst ``splitRow_of_scan) #[degree, literal, pair, hSize, hScan]
  let hl ← proveScanRow d degree fuel children.1 left
  let hr ← proveScanRow d degree fuel children.2 right
  return mkAppN (mkConst ``checkRow_split)
    #[degree, toExpr fuel, literal, left, right, checked, hl, hr]

-- The table tactic already produced checked literal definitions. Read those
-- values for proof generation and use their original expressions in the proof.
meta def readArray (read : Expr → Option α) (literal : Expr) : Option (Array α) := do
  guard (literal.isAppOfArity ``Array.mk 2)
  let (_, entries) ← literal.appArg!.listLit?
  return (← entries.mapM read).toArray

meta def readInt (literal : Expr) : Option ℤ := do
  let .app _ arg := literal | none
  let n ← arg.rawNatLit?
  if literal.isAppOfArity ``Int.ofNat 1 then
    return Int.ofNat n
  else if literal.isAppOfArity ``Int.negSucc 1 then
    return Int.negSucc n
  else
    none

meta def readTerm (literal : Expr) : Option (Array ℤ × Array ℤ) := do
  guard (literal.isAppOfArity ``Prod.mk 4)
  let #[_, _, weight, chebyshev] := literal.getAppArgs | none
  return (← readArray readInt weight, ← readArray readInt chebyshev)

meta def readTable (expr : Expr) (read : Expr → Option α) : MetaM α := do
  let .const name _ := expr | throwError "expected a checked table definition"
  let value := (← getConstInfoDefn name).value
  let some table := read value | throwError "expected a literal checked table"
  return table

private meta def replayScanBatch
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
      proveScanRow d degree fuel row expr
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

/-- Replay the shared coefficient and Bernstein tables with signed radix identities. -/
elab "dencil_packed_tables " n:num : tactic => do
  liftMetaTactic1 fun goal => do
    let proof ← replayPackedTables n.getNat
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      throwError "expected packed endpoint tables for the specified degree"
    goal.assign proof
    return none

/-- Replay a contiguous batch of the original checker. -/
elab "dencil_packed_batch " table:ident n:num fuel:num start:num count:num : tactic => do
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo table
  liftMetaTactic1 fun goal => do
    let value := (← getConstInfoDefn name).value
    let proof ← replayScanBatch value n.getNat fuel.getNat start.getNat count.getNat
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      throwError "expected the specified Dencil endpoint batch"
    goal.assign proof
    return none

/-- Verify every row of a degree, joining contiguous batches of at most twelve rows. -/
elab "dencil_packed_check " n:num fuel:num : tactic => do
  liftMetaTactic1 fun goal => do
    let degree := n.getNat
    let depth := fuel.getNat
    let width := 2 * degree - 1
    let tables ← replayPackedTables degree
    let ne := toExpr degree
    let fe := toExpr depth
    let batch := fun start count ↦ mkAppN (mkConst ``endpointBatch)
      #[ne, fe, toExpr start, toExpr count]
    let mut start := 0
    let mut proof ← proveEq (batch 0 0) (toExpr true)
    while start < width do
      let count := min 12 (width - start)
      let next ← replayScanBatch tables degree depth start count
      let joined := mkAppN (mkConst ``endpointBatch_append)
        #[ne, fe, toExpr 0, toExpr start, toExpr count, proof, next]
      start := start + count
      proof ← checkAux (← mkEq (batch 0 start) (toExpr true)) joined
    proof := mkAppN (mkConst ``endpointBatch_complete) #[ne, fe, proof]
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      throwError "expected the specified complete Dencil endpoint check"
    goal.assign proof
    return none

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
