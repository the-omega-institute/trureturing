/- GID: D5/S3/Analytic/Polynomial/DencilEndpointPackedReplay
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite25.endpoint_minimum_degree_25; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree25.degree_25_checked
   digest: Verify shared dense endpoint tables and contiguous Bernstein row batches using kernel equations. -/
import D5.S3.Analytic.Polynomial.DencilEndpointPackedLag
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Data.List.Iterate

open Finset Polynomial

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

open private dotCoeffs linearProduct denominatorFactors mulLinearList
  Matches matches_denominatorFactors matches_mulLinear matches_mul
  from D5.S3.Analytic.Polynomial.DencilEndpointCoefficients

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

private theorem mulLinear_size (width : ℕ) (c d : ℤ) (row : Array ℤ) :
    (mulLinear width c d row).size = width := by
  suffices ∀ (previous : ℤ) (row : List ℤ),
      (mulLinearList c d width previous row).length = width by
    exact this 0 row.toList
  induction width with
  | zero => intro previous row; rfl
  | succ width ih => intro previous row; simp [mulLinearList, ih]

private theorem denominatorFactors_size (width n start count : ℕ) :
    (denominatorFactors width n start count).size = width := by
  cases count with
  | zero => simp [denominatorFactors, linearProduct, constant, tabulate_size]
  | succ count => exact mulLinear_size ..

private theorem denominatorFactors_prepend (width n start count : ℕ) :
    let p : ℤ := (n - 1 - start : ℕ)
    denominatorFactors width n start (count + 1) =
      mulLinear width p (p + 1) (denominatorFactors width n (start + 1) count) := by
  dsimp only
  have hf : factors n start (count + 1) =
      linearFactor (n - 1 - start) * factors n (start + 1) count := by
    rw [factors, Finset.prod_range_succ', Nat.add_zero, mul_comm, factors]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.add_assoc, Nat.add_comm 1 i]
  apply Array.ext
  · rw [denominatorFactors_size, mulLinear_size]
  · intro i hi hi'
    have hit : i < width := by rwa [denominatorFactors_size] at hi
    have h₁ := matches_denominatorFactors width n start (count + 1) i hit
    have h₂ := matches_mulLinear (matches_denominatorFactors width n (start + 1) count)
      ((n - 1 - start : ℕ) : ℤ) (((n - 1 - start : ℕ) : ℤ) + 1) i hit
    rw [hf, linearFactor, ← h₂] at h₁
    simpa only [readCoeff_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi', Option.getD_some] using h₁

private def normalizedFactor (n i : ℕ) : ℤ × ℤ :=
  let a : ℤ := (n - (i + 3) : ℕ)
  (a * ((i : ℤ) + 2), a * ((i : ℤ) + 1))

private theorem normalizedCore_next {width n k : ℕ} {input output : Array ℤ}
    (hinput : linearProduct width (normalizedFactor n) k = input)
    (hstep : mulLinear width (normalizedFactor n k).1 (normalizedFactor n k).2 input = output) :
    linearProduct width (normalizedFactor n) (k + 1) = output := by
  rw [linearProduct, hinput, hstep]

private theorem normalizedCoeffs_of_core {width n m : ℕ} {input output : Array ℤ}
    (hinput : linearProduct width (normalizedFactor n) m = input)
    (hstep : scaleCoeffs width (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ)) input = output) :
    normalizedCoeffs width n m = output := by
  change scaleCoeffs width _ (linearProduct width (normalizedFactor n) m) = output
  rw [hinput, hstep]

private theorem scaleCore_step {width n j : ℕ} {input output : Array ℤ}
    (hj : 0 < j) (hjn : j < n)
    (hinput : denominatorFactors width n j (n - (j + 1)) = input)
    (hstep : mulLinear width (n - j : ℕ) ((n - j : ℕ) + (1 : ℤ)) input = output) :
    denominatorFactors width n (j - 1) (n - j) = output := by
  have h := denominatorFactors_prepend width n (j - 1) (n - (j + 1))
  dsimp only at h
  rw [show n - (j + 1) + 1 = n - j by omega,
    show n - 1 - (j - 1) = n - j by omega,
    show j - 1 + 1 = j by omega, hinput, hstep] at h
  exact h

private theorem scaleFactors_of_core {width n j : ℕ} {input output : Array ℤ}
    (hinput : denominatorFactors width n (j - 1) (n - j) = input)
    (hstep : scaleCoeffs width (n.factorial / j.factorial : ℕ) input = output) :
    scaleFactors width n j = output := by
  rw [scaleFactors, hinput, hstep]


private theorem mulCoeffs_linear (width : ℕ) (c d : ℤ) (a b : Array ℤ) :
    mulCoeffs width (mulLinear width c d a) b =
      mulLinear width c d (mulCoeffs width a b) := by
  have ha : Matches width a (ofCoeffList a.toList) := fun i _ ↦ (coeff_ofCoeffList _ _).symm
  have hb : Matches width b (ofCoeffList b.toList) := fun i _ ↦ (coeff_ofCoeffList _ _).symm
  apply Array.ext
  · rw [mulCoeffs, tabulate_size, mulLinear_size]
  · intro i hi hi'
    have hit : i < width := by rwa [mulCoeffs, tabulate_size] at hi
    have h₁ := matches_mul (matches_mulLinear ha c d) hb i hit
    have h₂ := matches_mulLinear (matches_mul ha hb) c d i hit
    rw [mul_assoc, ← h₂] at h₁
    simpa only [readCoeff_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi', Option.getD_some] using h₁

private theorem ratio_from_product {width n j : ℕ} {scale norm product result : Array ℤ}
    (ha : scaleFactors width n j = scale)
    (hb : ratioFactor width n j = norm)
    (hp : mulCoeffs width scale norm = product)
    (hresult : mulLinear width 0 1 product = result) :
    clearedRatioCoeffs width n j = result := by
  unfold ratioFactor at hb
  rw [clearedRatioCoeffs, ha, hb, mulCoeffs_linear, hp, hresult]

private theorem normalized_from_product {width n j : ℕ} {scale norm product result : Array ℤ}
    (ha : scaleFactors width n j = scale)
    (hb : normalizedCoeffs width n (j - 3) = norm)
    (hp : mulCoeffs width scale norm = product)
    (hresult : mulLinear width 1 1 (mulLinear width 1 1 product) = result) :
    clearedNormalizedCoeffs width n j = result := by
  rw [clearedNormalizedCoeffs, ha, hb, mulCoeffs_linear, mulCoeffs_linear, hp, hresult]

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

private theorem packedInputs_cons (base : ℕ) (row : Array ℤ) (rows : List (Array ℤ))
    (p : PackedRow) (ps : List PackedRow)
    (hp : packedRow base row.toList = p) (hps : packInputs base rows.toArray = ps) :
    packInputs base (row :: rows).toArray = p :: ps :=
  congrArg₂ List.cons hp hps

-- Check each numeric encoding before assembling the equality for the whole table.
private meta def provePackInputs (base : ℕ) (rows : Array (Array ℤ))
    (packed : List PackedRow) (source expected : Expr) : MetaM Expr := do
  let be := toExpr base
  let consRow := mkApp (mkConst ``List.cons [.zero]) rowType
  let consPacked := mkApp (mkConst ``List.cons [.zero]) (mkConst ``PackedRow)
  let mut tailRows := mkApp (mkConst ``List.nil [.zero]) rowType
  let mut tailPacked := mkApp (mkConst ``List.nil [.zero]) (mkConst ``PackedRow)
  let mut proof ← mkEqRefl tailPacked
  for (row, value) in (rows.toList.zip packed).reverse do
    let re := quoteRow row
    let ve := quotePackedRow value
    let h ← proveEq (mkApp2 (mkConst ``packedRow) be (.proj ``Array 0 re)) ve
    proof := mkAppN (mkConst ``packedInputs_cons)
      #[be, re, tailRows, ve, tailPacked, h, proof]
    tailRows := mkApp2 consRow re tailRows
    tailPacked := mkApp2 consPacked ve tailPacked
  let statement ← mkEq (mkApp2 (mkConst ``packInputs) be source) expected
  checkAux statement proof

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

-- The positive-j scale factors share successive suffixes of the same product.
private meta def replayScaleRows (width n : ℕ) : MetaM (Array (Array ℤ × Expr)) := do
  let w := toExpr width
  let ne := toExpr n
  let coreAt := fun j ↦ mkAppN (mkConst ``denominatorFactors)
    #[w, ne, toExpr (j - 1), toExpr (n - j)]
  let mut core := constant width 1
  let mut hCore ← proveEq (coreAt n) (quoteRow core)
  let mut rows := #[]
  for j in (List.range' 1 n).reverse do
    let je := toExpr j
    let factor := n.factorial / j.factorial
    let value := scaleCoeffs width factor core
    let coreExpr := quoteRow core
    let valueExpr := quoteRow value
    let hc ← proveEq (mkApp3 (mkConst ``scaleCoeffs) w (quoteInt factor) coreExpr) valueExpr
    let hScale ← checkAux (← mkEq (mkApp3 (mkConst ``scaleFactors) w ne je) valueExpr)
      (mkAppN (mkConst ``scaleFactors_of_core) #[w, ne, je, coreExpr, valueExpr, hCore, hc])
    rows := rows.push (value, hScale)
    if 1 < j then
      let p := n - (j - 1)
      let next := mulLinear width p ((p : ℤ) + 1) core
      let nextExpr := quoteRow next
      let previous := toExpr (j - 1)
      let hs ← proveEq (mkApp4 (mkConst ``mulLinear)
        w (quoteInt p) (quoteInt ((p : ℤ) + 1)) coreExpr) nextExpr
      let hj ← mkDecideProof (← mkAppM ``LT.lt #[toExpr (0 : ℕ), previous])
      let hjn ← mkDecideProof (← mkAppM ``LT.lt #[previous, ne])
      hCore ← checkAux (← mkEq (coreAt (j - 1)) nextExpr)
        (mkAppN (mkConst ``scaleCore_step)
          #[w, ne, previous, coreExpr, nextExpr, hj, hjn, hCore, hs])
      core := next
  let zero := scaleFactors width n 0
  let hZero ← proveEq (mkApp3 (mkConst ``scaleFactors) w ne (toExpr (0 : ℕ))) (quoteRow zero)
  return (rows.push (zero, hZero)).reverse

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
  let scales ← replayScaleRows width n
  let normCoreAt := fun m ↦ mkApp3 (mkConst ``linearProduct)
    w (mkApp (mkConst ``normalizedFactor) ne) (toExpr m)
  let mut normCore := constant width 1
  let mut hNormCore ← proveEq (normCoreAt 0) (quoteRow normCore)
  let normScale := ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ)
  for j in [:n + 1] do
    let je := toExpr j
    let (scale, hScale) := scales[j]!
    let scaleLit := quoteRow scale
    let linearStep := fun (c d : ℤ) row ↦
      mkApp4 (mkConst ``mulLinear) w (quoteInt c) (quoteInt d) row
    let m := j - 3
    let norm := scaleCoeffs width normScale normCore
    let normE := quoteRow norm
    let coreExpr := quoteRow normCore
    let hNorm ← proveEq (mkApp3 (mkConst ``scaleCoeffs) w (quoteInt normScale) coreExpr) normE
    let hn := mkAppN (mkConst ``normalizedCoeffs_of_core)
      #[w, ne, toExpr m, coreExpr, normE, hNormCore, hNorm]
    let (product, hProduct) ← provePackedMul width scale norm scaleLit normE
    let productExpr := quoteRow product
    let (ratioOperand, hOperand, ratioProduct, hRatioProduct) ← if j = 2 then do
      let b := constant width (n - 1 : ℕ)
      let be := quoteRow b
      let hb ← proveEq (mkApp3 (mkConst ``ratioFactor) w ne je) be
      let (value, proof) ← provePackedMul width scale b scaleLit be
      pure (be, hb, value, proof)
    else do
      let hj ← mkDecideProof (← mkAppM ``Ne #[je, toExpr (2 : ℕ)])
      let hb := mkAppN (mkConst ``ratioFactor_of_normalized) #[w, ne, je, normE, hj, hn]
      pure (normE, hb, product, hProduct)
    let ratio := mulLinear width 0 1 ratioProduct
    let ratioExpr := quoteRow ratio
    let ratioProductExpr := quoteRow ratioProduct
    let hLinear ← proveEq (linearStep 0 1 ratioProductExpr) ratioExpr
    let hRatio ← checkAux (← mkEq (mkApp3 (mkConst ``clearedRatioCoeffs) w ne je) ratioExpr)
      (mkAppN (mkConst ``ratio_from_product)
        #[w, ne, je, scaleLit, ratioOperand, ratioProductExpr, ratioExpr,
          hScale, hOperand, hRatioProduct, hLinear])
    ratios := ratios.push ratio
    ratioProofs := ratioProofs.push hRatio
    let norm := mulLinear width 1 1 (mulLinear width 1 1 product)
    let normExpr := quoteRow norm
    let hDouble ← proveEq (linearStep 1 1 (linearStep 1 1 productExpr)) normExpr
    let hNorm ← checkAux (← mkEq (mkApp3 (mkConst ``clearedNormalizedCoeffs) w ne je) normExpr)
      (mkAppN (mkConst ``normalized_from_product)
        #[w, ne, je, scaleLit, normE, productExpr, normExpr, hScale, hn, hProduct, hDouble])
    normalized := normalized.push norm
    normProofs := normProofs.push hNorm
    if 3 ≤ j && j < n then
      let (c, d) := normalizedFactor n m
      let next := mulLinear width c d normCore
      let nextExpr := quoteRow next
      let hs ← proveEq (linearStep c d coreExpr) nextExpr
      hNormCore ← checkAux (← mkEq (normCoreAt (m + 1)) nextExpr)
        (mkAppN (mkConst ``normalizedCore_next)
          #[w, ne, toExpr m, coreExpr, nextExpr, hNormCore, hs])
      normCore := next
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
  let hr ← provePackInputs base ratios ratioEncodings re packedRatios
  let hn ← provePackInputs base normalized normEncodings nme packedNormalized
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

private meta def readShiftedNat (e : Expr) : Option Nat := do
  guard (e.isAppOfArity ``Nat.shiftLeft 2)
  let high ← e.appFn!.appArg!.rawNatLit?
  let shift ← e.appArg!.rawNatLit?
  return high <<< shift

meta def readInt (literal : Expr) : Option ℤ := do
  let .app _ arg := literal | none
  let n ← arg.rawNatLit? <|> (do
    if arg.isAppOfArity ``Nat.pred 1 then
      return (← readShiftedNat arg.appArg!).pred
    readShiftedNat arg)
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
