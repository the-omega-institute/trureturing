/- GID: D5/S3/Analytic/Polynomial/DencilEndpointReplay
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite23.odd_endpoint_minimum_le_23; instance=D5/S3/Analytic/Polynomial/DencilEndpointFinite23.degree_23_checked
   digest: Stage exact coefficient and subdivision equations for Dencil's finite certificates. -/
import D5.S3.Analytic.Polynomial.DencilEndpointCoefficients

/-! Replay the integer checker with separate kernel equations for the
coefficient table entries, each Bernstein parameter row, and its dyadic children.
The proved equations reuse the computed coefficients across parameter rows. -/

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

private def cachedTerms (n : ℕ) (denominator : Array ℤ)
    (ratios normalized : Array (Array ℤ)) : Array (Array ℤ × Array ℤ) :=
  tabulate (n - 1) fun k ↦
    (weightCoeffs (2 * n - 1) n k denominator ratios normalized, (chebyshevPair n k).1)

theorem endpointTerms_eq {n : ℕ} {denominator : Array ℤ}
    {ratios normalized : Array (Array ℤ)} {terms : Array (Array ℤ × Array ℤ)}
    (hd : denominatorCoeffs (2 * n - 1) n = denominator)
    (hr : tabulate (n + 1) (clearedRatioCoeffs (2 * n - 1) n) = ratios)
    (hn : tabulate (n + 1) (clearedNormalizedCoeffs (2 * n - 1) n) = normalized)
    (ht : cachedTerms n denominator ratios normalized = terms) :
    endpointTerms n = terms := by
  simpa only [endpointTerms, hd, hr, hn, cachedTerms] using ht

theorem endpointSquare_eq {n : ℕ} {denominator square : Array ℤ}
    (hd : denominatorCoeffs (2 * n - 1) n = denominator)
    (hs : mulCoeffs (2 * n - 1) denominator denominator = square) :
    endpointDenominatorSquare n = square := by
  simpa only [endpointDenominatorSquare, hd] using hs

def parameterRow (n i : ℕ) (square : Array ℤ)
    (terms : Array (Array ℤ × Array ℤ)) : Array ℤ :=
  tabulate (n - 3 + 1) (marginBernstein n (n - 3).factorial
    (marginCoefficients n i square terms))

private theorem checked_of_replay {n fuel : ℕ} {square : Array ℤ}
    {terms : Array (Array ℤ × Array ℤ)}
    (hs : endpointDenominatorSquare n = square) (ht : endpointTerms n = terms)
    (hrows : ((List.range (2 * n - 1)).all fun i ↦
      checkRow (n - 3) fuel (parameterRow n i square terms)) = true) :
    checkEndpointMinimum n fuel = true := by
  simpa only [checkEndpointMinimum, hs, ht, parameterRow] using hrows

theorem checkRow_leaf {d fuel : ℕ} {row : Array ℤ}
    (h : rowNonneg d row = true) : checkRow d fuel row = true := by
  cases fuel <;> simp [checkRow, h]

theorem checkRow_split {d fuel : ℕ} {row left right : Array ℤ}
    (h : splitRow d row = (left, right))
    (hl : checkRow d fuel left = true) (hr : checkRow d fuel right = true) :
    checkRow d (fuel + 1) row = true := by
  simp [checkRow, h, hl, hr]

theorem checkRow_replace {d fuel : ℕ} {original row : Array ℤ}
    (h : original = row) (hc : checkRow d fuel row = true) :
    checkRow d fuel original = true := h ▸ hc

theorem all_cons {i : ℕ} {is : List ℕ} {p : ℕ → Bool}
    (hi : p i = true) (hs : is.all p = true) : (i :: is).all p = true := by
  simp [hi, hs]

theorem map_cons_eq {α : Type} (f : ℕ → α) {i : ℕ} {is : List ℕ}
    {value : α} {values : List α}
    (h : f i = value) (hs : is.map f = values) :
    (i :: is).map f = value :: values :=
  congrArg₂ List.cons h hs

theorem tabulate_of_map {α : Type} {width : ℕ} {f : ℕ → α}
    {values : List α} (h : (List.range width).map f = values) :
    tabulate width f = Array.mk values :=
  congrArg List.toArray h

open Lean Meta Elab Tactic

-- Write v as its odd part shifted left by its number of trailing zero bits.
-- Large certificate literals sharing their low 64 bits collide in the pinned exporter.
private meta def quoteShiftedNat (v : Nat) : Expr :=
  let shift := (v ^^^ (v - 1)).log2
  mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit (v >>> shift)) (mkRawNatLit shift)

private meta def quoteMagnitude (v : Nat) : Expr :=
  if v < 2 ^ 64 then mkRawNatLit v
  else if v % 2 ^ 64 == 0 then quoteShiftedNat v
  else if (v + 1) % 2 ^ 64 == 0 then mkApp (mkConst ``Nat.pred) (quoteShiftedNat (v + 1))
  else mkRawNatLit v

meta def quoteInt : ℤ → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (quoteMagnitude n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (quoteMagnitude n)

meta def quoteArray (type : Expr) (quoteElem : α → Expr) (xs : Array α) : Expr :=
  let nil := mkApp (mkConst ``List.nil [.zero]) type
  let cons := mkApp (mkConst ``List.cons [.zero]) type
  let entries := xs.foldr (fun x rest ↦ mkApp2 cons (quoteElem x) rest) nil
  mkApp2 (mkConst ``Array.mk [.zero]) type entries

meta def quoteRow (row : Array ℤ) : Expr :=
  quoteArray (mkConst ``Int) quoteInt row

meta def rowType : Expr := toTypeExpr (Array ℤ)

meta def quotePair (p : Array ℤ × Array ℤ) : Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) rowType rowType (quoteRow p.1) (quoteRow p.2)

-- The executable recurrence proposes a literal right-hand side. The kernel
-- checks each equation by reflexivity and the remaining stages use the theorem.
meta def proveEq (lhs rhs : Expr) : MetaM Expr := do
  let statement ← mkEq lhs rhs
  let proof ← mkEqRefl rhs
  return mkConst (← withOptions (Elab.async.set · false) do mkAuxLemma [] statement proof)

-- Verify one table entry per auxiliary theorem so kernel reduction of a large
-- coefficient table does not have to keep all intermediate expressions live.
private meta def proveTable (type : Expr) (width : ℕ) (f : Expr)
    (valueAt : ℕ → Expr) : MetaM Expr := do
  let cons := mkApp (mkConst ``List.cons [.zero]) type
  let mut values := mkApp (mkConst ``List.nil [.zero]) type
  let mut indexes : List ℕ := []
  let mut proof ← mkEqRefl values
  for i in (List.range width).reverse do
    let index := toExpr i
    let value := valueAt i
    let hi ← proveEq (mkApp f index) value
    proof := mkAppN (mkConst ``map_cons_eq) #[type, f, index, toExpr indexes, value, values, hi, proof]
    values := mkApp2 cons value values
    indexes := i :: indexes
  let fullProof := mkAppN (mkConst ``tabulate_of_map) #[type, toExpr width, f, values, proof]
  let statement ← inferType fullProof
  return mkConst (← withOptions (Elab.async.set · false) do mkAuxLemma [] statement fullProof)

private meta def proveRow (d : ℕ) (degree : Expr) (fuel : ℕ) (row : Array ℤ)
    (literal : Expr) : MetaM Expr := do
  if rowNonneg d row then
    let leaf ← proveEq (mkApp2 (mkConst ``rowNonneg) degree literal) (toExpr true)
    return mkAppN (mkConst ``checkRow_leaf) #[degree, toExpr fuel, literal, leaf]
  let fuel + 1 := fuel | throwError "subdivision budget exhausted"
  let children := splitRow d row
  let left := quoteRow children.1
  let right := quoteRow children.2
  let checked ← proveEq (mkApp2 (mkConst ``splitRow) degree literal) (quotePair children)
  let hl ← proveRow d degree fuel children.1 left
  let hr ← proveRow d degree fuel children.2 right
  return mkAppN (mkConst ``checkRow_split) #[degree, toExpr fuel, literal, left, right, checked, hl, hr]

private meta def replayEndpoint (n fuel : ℕ) : MetaM Expr := do
  let width := 2 * n - 1
  let d := n - 3
  let degree := toExpr d
  let nExpr := toExpr n
  let widthExpr := toExpr width
  let denominator := denominatorCoeffs width n
  let ratios := tabulate (n + 1) (clearedRatioCoeffs width n)
  let normalized := tabulate (n + 1) (clearedNormalizedCoeffs width n)
  let square := mulCoeffs width denominator denominator
  let terms := cachedTerms n denominator ratios normalized
  let denExpr := quoteRow denominator
  let ratioExpr := quoteArray rowType quoteRow ratios
  let normExpr := quoteArray rowType quoteRow normalized
  let squareExpr := quoteRow square
  let termsExpr := quoteArray (toTypeExpr (Array ℤ × Array ℤ)) quotePair terms
  let hDen ← proveEq (mkApp2 (mkConst ``denominatorCoeffs) widthExpr nExpr) denExpr
  let hRatios ← proveTable rowType (n + 1)
    (mkApp2 (mkConst ``clearedRatioCoeffs) widthExpr nExpr) fun i ↦ quoteRow (ratios.getD i #[])
  let hNormalized ← proveTable rowType (n + 1)
    (mkApp2 (mkConst ``clearedNormalizedCoeffs) widthExpr nExpr) fun i ↦
      quoteRow (normalized.getD i #[])
  let hSquare ← proveEq (mkApp3 (mkConst ``mulCoeffs) widthExpr denExpr denExpr) squareExpr
  let termAt := mkLambda `k .default (mkConst ``Nat) <|
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) rowType rowType
      (mkAppN (mkConst ``weightCoeffs) #[widthExpr, nExpr, .bvar 0, denExpr, ratioExpr, normExpr])
      (.proj ``Prod 0 (mkApp2 (mkConst ``chebyshevPair) nExpr (.bvar 0)))
  let hTerms ← proveTable (toTypeExpr (Array ℤ × Array ℤ)) (n - 1) termAt fun i ↦
      quotePair (terms.getD i (#[], #[]))
  let sq := mkAppN (mkConst ``endpointSquare_eq) #[nExpr, denExpr, squareExpr, hDen, hSquare]
  let ht := mkAppN (mkConst ``endpointTerms_eq)
    #[nExpr, denExpr, ratioExpr, normExpr, termsExpr, hDen, hRatios, hNormalized, hTerms]
  let predicate := mkLambda `i .default (mkConst ``Nat) <|
    mkApp3 (mkConst ``checkRow) degree (toExpr fuel)
      (mkApp4 (mkConst ``parameterRow) nExpr (.bvar 0) squareExpr termsExpr)
  let mut indexes : List ℕ := []
  let mut proof ← mkEqRefl (toExpr true)
  for i in (List.range width).reverse do
    let row := parameterRow n i square terms
    let expr := quoteRow row
    let source := mkApp4 (mkConst ``parameterRow) nExpr (toExpr i) squareExpr termsExpr
    let eq ← proveEq source expr
    let checked ← proveRow d degree fuel row expr
    let rowProof := mkAppN (mkConst ``checkRow_replace) #[degree, toExpr fuel, source, expr, eq, checked]
    proof := mkAppN (mkConst ``all_cons) #[toExpr i, toExpr indexes, predicate, rowProof, proof]
    indexes := i :: indexes
  return mkAppN (mkConst ``checked_of_replay) #[nExpr, toExpr fuel, squareExpr, termsExpr, sq, ht, proof]

/-- Prove a concrete `checkEndpointMinimum n fuel = true` by replaying its
coefficient and subdivision equations in the kernel. -/
elab "dencil_endpoint_replay " n:num fuel:num : tactic => do
  liftMetaTactic1 fun goal => do
    let proof ← replayEndpoint n.getNat fuel.getNat
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      throwError "expected the specified Dencil endpoint check"
    goal.assign proof
    return none

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
