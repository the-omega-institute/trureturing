/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Matrix
   generality: I
   mirror-B: none(waiver:internal-certificate-elaboration)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Witness interpretation and LRAT replay for width-twelve matrices. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Replay

/-! Witness interpretation and LRAT replay for width-twelve matrices. -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
open D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
open Sat Set

abbrev MatrixVertex := Fin 8 ⊕ Fin 12

/-- Red crossing edges can be read in either direction. -/
def RedCross (red : Fin 8 → Fin 12 → Bool) : MatrixVertex → MatrixVertex → Prop
  | .inl i, .inr j => red i j = true
  | .inr j, .inl i => red i j = true
  | .inl _, .inl _ | .inr _, .inr _ => False

/-- Marked matrix indices are the indicated initial segment of each side. -/
def IsMarked (a b : ℕ) : MatrixVertex → Prop
  | .inl i => i.val < a
  | .inr j => j.val < b

/-- The crossing constraints imposed by avoiding both colors of the target.
The row and path constraints express the geometric exclusions. The remaining
fields specify the order within the two blocks of each side. -/
structure AvoidingMatrix (a b : ℕ) (red : Fin 8 → Fin 12 → Bool) : Prop where
  rows : ∀ (i : Fin 8) (s : Set (Fin 12)),
    (if i.val < a then 7 ≤ s.ncard else 6 ≤ s.ncard) → ∃ j ∈ s, red i j = true
  paths : ∀ p : Fin 7 ↪ MatrixVertex, IsMarked a b (p 0) → IsMarked a b (p 6) →
    7 ≤ ({w | IsMarked a b w} \ range p).ncard →
    ∃ i : Fin 6, ¬ RedCross red (p i.castSucc) (p i.succ)
  rowOrder : RowsDecreasing a red
  columnOrder : ColumnsDecreasing b red

local instance : Membership Literal Clause := inferInstanceAs (Membership Literal (List Literal))

private def valuation {n : ℕ} (red : Fin 8 → Fin n → Bool) : Valuation :=
  fun k => ∃ i j, crossVariableIndex i j = k ∧ red i j = true

private theorem valuation_at {n : ℕ} (red : Fin 8 → Fin n → Bool) (i : Fin 8) (j : Fin n) :
    valuation red (crossVariableIndex i j) ↔ red i j = true := by
  refine ⟨?_, fun h => ⟨i, j, rfl, h⟩⟩
  rintro ⟨u, w, hu, h⟩
  have he := finProdFinEquiv.injective (Fin.ext hu)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact h

private theorem satisfies_of_no_falsification (v : Valuation) (c : List Literal) :
    (¬ ∀ l ∈ c, v.neg l) → v.satisfies c := by
  induction c with
  | nil =>
    intro h
    exact h (by simp)
  | cons l c ih =>
    intro h hl
    apply ih
    intro hc
    exact h (by
      intro l' hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact hl
      · exact hc l' hl')

private theorem red_of_false_negative {n : ℕ} {red : Fin 8 → Fin n → Bool}
    {i : Fin 8} {j : Fin n} (h : (valuation red).neg (negativeCrossLiteral i j)) :
    red i j = true := (valuation_at _ _ _).mp h

private theorem blue_of_false_positive {n : ℕ} {red : Fin 8 → Fin n → Bool}
    {i : Fin 8} {j : Fin n} (h : (valuation red).neg (positiveCrossLiteral i j)) :
    red i j = false := Bool.eq_false_iff.mpr (fun he => h ((valuation_at _ _ _).mpr he))

/-- The unordered crossing pair has one vertex on each side. -/
def CrossingPair (x y : MatrixVertex) (i : Fin 8) (j : Fin 12) : Prop :=
  (x = .inl i ∧ y = .inr j) ∨ (x = .inr j ∧ y = .inl i)

private theorem equal_of_false_pair {n : ℕ} {c : Clause} {red : Fin 8 → Fin n → Bool}
    (hf : ∀ l ∈ c, (valuation red).neg l)
    {i i' : Fin 8} {j j' : Fin n} (h : ContainsEqualPair c i j i' j') : red i j = red i' j' := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact (blue_of_false_positive (hf _ h)).trans (blue_of_false_positive (hf _ h')).symm
  · exact (red_of_false_negative (hf _ h)).trans (red_of_false_negative (hf _ h')).symm

private theorem not_false_of_rowOrder {n a : ℕ} {red : Fin 8 → Fin n → Bool} {c : Clause}
    {i j : Fin 8} {k : Fin n} (h : RowOrderClause a c i j k) (rows : RowsDecreasing a red)
    (hf : ∀ l ∈ c, (valuation red).neg l) : False :=
  rows i j h.1 h.2.1 k (fun l hl => equal_of_false_pair hf (h.2.2.1 l hl))
    ⟨blue_of_false_positive (hf _ h.2.2.2.1), red_of_false_negative (hf _ h.2.2.2.2)⟩

private theorem not_false_of_columnOrder {n b : ℕ} {red : Fin 8 → Fin n → Bool} {c : Clause}
    {i j : Fin n} {k : Fin 8} (h : ColumnOrderClause b c i j k)
    (columns : ColumnsDecreasing b red) (hf : ∀ l ∈ c, (valuation red).neg l) : False :=
  columns i j h.1 h.2.1 k (fun l hl => equal_of_false_pair hf (h.2.2.1 l hl))
    ⟨blue_of_false_positive (hf _ h.2.2.2.1), red_of_false_negative (hf _ h.2.2.2.2)⟩

/-- The marked CNFs use row clauses, path clauses, and the two kinds of
lexicographic clauses. A clause can contain more literals than its witness requires. -/
inductive MarkedClause (a b : ℕ) (c : Clause) : Prop
  | row (i : Fin 8) (s : Set (Fin 12))
      (hs : (if i.val < a then 7 ≤ s.ncard else 6 ≤ s.ncard))
      (h : ∀ j ∈ s, positiveCrossLiteral i j ∈ c)
  | path (p : Fin 7 ↪ MatrixVertex) (hstart : IsMarked a b (p 0)) (hend : IsMarked a b (p 6))
      (hleaves : 7 ≤ ({w | IsMarked a b w} \ range p).ncard)
      (h : ∀ k : Fin 6, ∃ i j, CrossingPair (p k.castSucc) (p k.succ) i j ∧ negativeCrossLiteral i j ∈ c)
  | rowOrder (i j : Fin 8) (k : Fin 12) (hij : i < j) (hmark : i.val < a ↔ j.val < a)
      (hprefix : ∀ l < k, ContainsEqualPair c i l j l)
      (hfirst : positiveCrossLiteral i k ∈ c) (hsecond : negativeCrossLiteral j k ∈ c)
  | columnOrder (i j : Fin 12) (k : Fin 8) (hij : i < j) (hmark : i.val < b ↔ j.val < b)
      (hprefix : ∀ l < k, ContainsEqualPair c l i l j)
      (hfirst : positiveCrossLiteral k i ∈ c) (hsecond : negativeCrossLiteral k j ∈ c)

/-- An LRAT refutation of a marked formula excludes the corresponding avoiding
matrix once each initial clause has its graph or order witness. -/
theorem not_avoidingMatrix_of_refutation {a b : ℕ} {cnf : Fmla}
    (hclauses : ∀ c ∈ cnf, MarkedClause a b c)
    (hrefute : D5.S0.Certificates.LRATUnsatisfiable.Refutation cnf)
    (red : Fin 8 → Fin 12 → Bool) : ¬ AvoidingMatrix a b red := by
  intro avoid
  apply hrefute.sound (valuation red)
  refine ⟨fun c hc => satisfies_of_no_falsification _ _ (fun hf => ?_)⟩
  cases hclauses c hc with
  | row i s hs h =>
    obtain ⟨j, hj, hr⟩ := avoid.rows i s hs
    exact Bool.false_ne_true ((blue_of_false_positive (hf _ (h j hj))).symm.trans hr)
  | path p hstart hend hleaves h =>
    obtain ⟨k, hk⟩ := avoid.paths p hstart hend hleaves
    obtain ⟨i, j, hcross, hlit⟩ := h k
    have hr : red i j = true := red_of_false_negative (hf _ hlit)
    apply hk
    rcases hcross with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> exact hr
  | rowOrder i j k hij hmark hprefix hfirst hsecond =>
    exact not_false_of_rowOrder ⟨hij, hmark, hprefix, hfirst, hsecond⟩ avoid.rowOrder hf
  | columnOrder i j k hij hmark hprefix hfirst hsecond =>
    exact not_false_of_columnOrder ⟨hij, hmark, hprefix, hfirst, hsecond⟩ avoid.columnOrder hf
local instance literalDecidableEq : DecidableEq Literal
  | .pos i, .pos j =>
      if h : i = j then isTrue (congrArg Literal.pos h)
      else isFalse (fun he => h (Literal.pos.inj he))
  | .neg i, .neg j =>
      if h : i = j then isTrue (congrArg Literal.neg h)
      else isFalse (fun he => h (Literal.neg.inj he))
  | .pos _, .neg _ => isFalse (by intro h; cases h)
  | .neg _, .pos _ => isFalse (by intro h; cases h)

local instance : BEq Literal := ⟨fun x y => decide (x = y)⟩

local instance : LawfulBEq Literal where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

private def decideListMem (l : Literal) (c : List Literal) : Decidable (l ∈ c) :=
  inferInstance

local instance clauseDecidableMem (l : Literal) (c : Clause) : Decidable (l ∈ c) :=
  decideListMem l c

local instance {n : ℕ} (c : Clause) (i i' : Fin 8) (j j' : Fin n) :
    Decidable (ContainsEqualPair c i j i' j') :=
  inferInstanceAs (Decidable (
    (positiveCrossLiteral i j ∈ c ∧ positiveCrossLiteral i' j' ∈ c) ∨
    (negativeCrossLiteral i j ∈ c ∧ negativeCrossLiteral i' j' ∈ c)))

local instance {n : ℕ} (a : ℕ) (c : Clause) (i j : Fin 8) (k : Fin n) :
    Decidable (RowOrderClause a c i j k) :=
  inferInstanceAs (Decidable (i < j ∧ (i.val < a ↔ j.val < a) ∧
    (∀ l < k, ContainsEqualPair c i l j l) ∧
    positiveCrossLiteral i k ∈ c ∧ negativeCrossLiteral j k ∈ c))

local instance {n : ℕ} (b : ℕ) (c : Clause) (i j : Fin n) (k : Fin 8) :
    Decidable (ColumnOrderClause b c i j k) :=
  inferInstanceAs (Decidable (i < j ∧ (i.val < b ↔ j.val < b) ∧
    (∀ l < k, ContainsEqualPair c l i l j) ∧
    positiveCrossLiteral k i ∈ c ∧ negativeCrossLiteral k j ∈ c))

private def vertex (i : ℕ) : MatrixVertex :=
  if i < 8 then .inl (Fin.ofNat 8 i) else .inr (Fin.ofNat 12 (i - 8))

private def vertexVector (entries : List ℕ) : Fin 7 → MatrixVertex :=
  fun i => vertex (entries[i.val]?.getD 0)

local instance (a b : ℕ) (w : MatrixVertex) : Decidable (IsMarked a b w) := by
  cases w <;> exact inferInstanceAs (Decidable (_ < _))

private def markedOffPath (a b : ℕ) (p : Fin 7 → MatrixVertex) : Finset MatrixVertex :=
  Finset.univ.filter (fun w => IsMarked a b w ∧ ∀ i, p i ≠ w)

private theorem markedOffPath_card (a b : ℕ) (p : Fin 7 → MatrixVertex) :
    (markedOffPath a b p).card = ({w | IsMarked a b w} \ range p).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [markedOffPath, mem_range, not_exists]

private def CheckedCross (c : Clause) : MatrixVertex → MatrixVertex → Prop
  | .inl i, .inr j | .inr j, .inl i => negativeCrossLiteral i j ∈ c
  | _, _ => False

local instance (c : Clause) (x y : MatrixVertex) : Decidable (CheckedCross c x y) := by
  cases x <;> cases y <;> simp only [CheckedCross] <;> infer_instance

private theorem CheckedCross.witness {c : Clause} {x y : MatrixVertex} (h : CheckedCross c x y) :
    ∃ i j, CrossingPair x y i j ∧ negativeCrossLiteral i j ∈ c := by
  cases x <;> cases y
  · exact h.elim
  · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, h⟩
  · exact h.elim

private theorem checkedMarkedPath (a b : ℕ) (c : Clause) (entries : List ℕ)
    (ok : let p := vertexVector entries
          decide (Function.Injective p ∧ IsMarked a b (p 0) ∧ IsMarked a b (p 6) ∧
            7 ≤ (markedOffPath a b p).card ∧
            ∀ k : Fin 6, CheckedCross c (p k.castSucc) (p k.succ)) = true) :
    MarkedClause a b c := by
  simp only [] at ok
  obtain ⟨hp, hstart, hend, hleaves, he⟩ := of_decide_eq_true ok
  exact .path ⟨_, hp⟩ hstart hend ((markedOffPath_card _ _ _).subst hleaves)
    (fun k => (he k).witness)

private theorem checkedMarkedRow (a b : ℕ) (c : Clause) (r : ℕ) (entries : List ℕ)
    (ok : let i := Fin.ofNat 8 r
          let s := (entries.map (Fin.ofNat 12)).toFinset
          decide ((if i.val < a then 7 ≤ s.card else 6 ≤ s.card) ∧
            ∀ j ∈ s, positiveCrossLiteral i j ∈ c) = true) :
    MarkedClause a b c := by
  simp only [] at ok
  obtain ⟨hcard, he⟩ := of_decide_eq_true ok
  exact .row _ (↑_ : Set (Fin 12)) (by simpa only [ncard_coe_finset] using hcard) he

private theorem checkedMarkedRowOrder (a b : ℕ) (c : Clause) (i j k : ℕ)
    (ok : decide (RowOrderClause a c (Fin.ofNat 8 i) (Fin.ofNat 8 j) (Fin.ofNat 12 k)) = true) :
    MarkedClause a b c := by
  obtain ⟨hlt, hm, hp, hi, hj⟩ := of_decide_eq_true ok
  exact .rowOrder _ _ _ hlt hm hp hi hj

private theorem checkedMarkedColumnOrder (a b : ℕ) (c : Clause) (i j k : ℕ)
    (ok : decide (ColumnOrderClause b c (Fin.ofNat 12 i) (Fin.ofNat 12 j) (Fin.ofNat 8 k)) = true) :
    MarkedClause a b c := by
  obtain ⟨hlt, hm, hp, hi, hj⟩ := of_decide_eq_true ok
  exact .columnOrder _ _ _ hlt hm hp hi hj

private theorem allClauses_one (P : Clause → Prop) (c : Clause) (h : P c) :
    ∀ d ∈ Fmla.one c, P d := by
  intro d hd
  have he : d = c := List.mem_singleton.mp hd
  exact he.symm ▸ h

private theorem allClauses_and (P : Clause → Prop) (f g : Fmla)
    (hf : ∀ c ∈ f, P c) (hg : ∀ c ∈ g, P c) : ∀ c ∈ f.and g, P c := by
  intro c hc
  exact (List.mem_append.mp hc).elim (hf c) (hg c)

open Lean Elab Term
open Mathlib.Tactic.Sat (buildClause)

private def Clausewise (p : Sat.Clause → Prop) (f : Sat.Fmla) : Prop :=
  ∀ c ∈ f, p c

-- Follow the balanced conjunction tree produced by Mathlib's DIMACS elaborator.
private partial def buildClausewise (p : Expr) (proofs : Array Expr) (formula : Expr)
    (start stop : Nat) : Expr :=
  if stop - start = 1 then
    mkApp3 (mkConst ``allClauses_one) p formula.appArg! proofs[start]!
  else
    let mid := start + (stop - start) / 2
    let left := formula.appFn!.appArg!
    let right := formula.appArg!
    mkApp5 (mkConst ``allClauses_and) p left right
      (buildClausewise p proofs left start mid) (buildClausewise p proofs right mid stop)

-- Each line records the witness tag and its indices before the DIMACS literals.
private def readRow (line : String) : Except String (List Nat × Array Int) := do
  let (witness, clause) ← match line.splitOn " | " with
    | [witness, clause] => pure (witness, clause)
    | _ => throw s!"expected a witness and a clause: {line}"
  let witness ← (witness.splitOn " ").mapM fun token =>
    match token.toNat? with
    | some n => pure n
    | none => throw s!"invalid witness index: {token}"
  let clause ← (clause.splitOn " ").mapM fun token =>
    match token.toInt? with
    | some i => pure i
    | none => throw s!"invalid DIMACS literal: {token}"
  pure (witness, clause.toArray)

private def exprTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

private def markedLeaf (a b c : Expr) (w : List Nat) : Except String Expr :=
  match w with
  | [0, v₀, v₁, v₂, v₃, v₄, v₅, v₆] =>
    pure (mkApp5 (mkConst ``checkedMarkedPath) a b c (toExpr [v₀, v₁, v₂, v₃, v₄, v₅, v₆])
      exprTrue)
  | 1 :: i :: cols =>
    pure (mkApp6 (mkConst ``checkedMarkedRow) a b c (toExpr i) (toExpr cols) exprTrue)
  | [2, i, j, k] =>
    pure (mkApp7 (mkConst ``checkedMarkedRowOrder) a b c (toExpr i) (toExpr j) (toExpr k) exprTrue)
  | [3, i, j, k] =>
    pure (mkApp7 (mkConst ``checkedMarkedColumnOrder) a b c (toExpr i) (toExpr j)
      (toExpr k) exprTrue)
  | _ => throw s!"invalid marked witness: {w}"

open Mathlib.Tactic.Sat in
-- Name the larger parts of the balanced formula so clause proofs can refer to them directly.
private inductive FormulaTree where
  | block (formula : Expr) (start stop : Nat)
  | branch (formula : Expr) (left right : FormulaTree)

private def FormulaTree.expr : FormulaTree → Expr
  | .block formula .. | .branch formula .. => formula

private def addProof (kind : Name) (type value : Expr) : TermElabM Expr := do
  let name ← mkAuxDeclName kind
  addDecl <| .thmDecl { name, levelParams := [], type, value }
  pure (mkConst name)

open Mathlib.Tactic.Sat in
private partial def buildFormulaTree (clauses : Array (Array Int)) (start stop : Nat) :
    TermElabM FormulaTree := do
  if stop - start ≤ 16 then
    return .block (buildConj clauses start stop) start stop
  let mid := start + (stop - start) / 2
  let left ← buildFormulaTree clauses start mid
  let right ← buildFormulaTree clauses mid stop
  let name ← mkAuxDeclName `crossingFormula
  addDecl <| .defnDecl {
    name
    levelParams := []
    type := mkConst ``Sat.Fmla
    value := mkApp2 (mkConst ``Sat.Fmla.and) left.expr right.expr
    hints := .regular 0
    safety := .safe
  }
  return .branch (mkConst name) left right

open Mathlib.Tactic.Sat in
private partial def buildInitialProofs (clauses : Array (Array Int)) (context : Expr)
    (tree : FormulaTree) (included : Expr) (database : Std.HashMap Nat Mathlib.Tactic.Sat.Clause) :
    TermElabM (Std.HashMap Nat Mathlib.Tactic.Sat.Clause) := do
  match tree with
  | .block formula start stop =>
    let (_, block) := buildClauses clauses context start stop formula included (start, {})
    let mut db := database
    for (id, clause) in block.toArray do
      let proof ← addProof `initialClause
        (mkApp2 (mkConst ``Sat.Fmla.proof) context clause.expr) clause.proof
      db := db.insert id { clause with proof }
    return db
  | .branch _ left right =>
    let leftProof ← addProof `subsumes
      (mkApp2 (mkConst ``Sat.Fmla.subsumes) context left.expr)
      (mkApp4 (mkConst ``Sat.Fmla.subsumes_left) context left.expr right.expr included)
    let rightProof ← addProof `subsumes
      (mkApp2 (mkConst ``Sat.Fmla.subsumes) context right.expr)
      (mkApp4 (mkConst ``Sat.Fmla.subsumes_right) context left.expr right.expr included)
    let db ← buildInitialProofs clauses context left leftProof database
    buildInitialProofs clauses context right rightProof db

private partial def buildWitnessProofs (p : Expr) (proofs : Array Expr)
    (tree : FormulaTree) : TermElabM Expr := do
  let type := mkApp2 (mkConst ``Clausewise) p tree.expr
  let value ← match tree with
    | .block formula start stop => pure (buildClausewise p proofs formula start stop)
    | .branch _ left right => do
      let leftProof ← buildWitnessProofs p proofs left
      let rightProof ← buildWitnessProofs p proofs right
      pure (mkApp5 (mkConst ``allClauses_and) p left.expr right.expr
        leftProof rightProof)
  addProof `clauseWitnesses type value

open Mathlib.Tactic.Sat in
-- Each derived clause is checked against the same context before later steps can use it.
private def refuteFormula (clauses : Array (Array Int)) (steps : Array LRATStep)
    (tree : FormulaTree) : TermElabM Expr := do
  let context := tree.expr
  let included := mkApp (mkConst ``Sat.Fmla.subsumes_self) context
  let mut database ← buildInitialProofs clauses context tree included {}
  for step in steps do
    match step with
    | .del ids => database := ids.foldl (·.erase ·) database
    | .add id literals hints =>
      let expr := buildClause literals
      let .ok value := buildProofStep database literals hints context expr
        | throwError "invalid LRAT step {id}"
      let proof ← addProof `rupStep (mkApp2 (mkConst ``Sat.Fmla.proof) context expr) value
      if literals.isEmpty then return proof
      database := database.insert id { lits := literals, expr, proof }
  throwError "empty clause absent"

open Mathlib.Tactic.Sat in
private def replay (width : Nat) (p : Expr)
    (leaf : Expr → List Nat → Except String Expr)
    (result : Expr → Expr → Expr → Expr)
    (certificate trace : String) : TermElabM Expr := do
  let data ← ((certificate.splitOn "\n").filter (· != "")).mapM fun line =>
    match readRow line with
    | .ok row => pure row
    | .error message => throwError message
  if data.isEmpty then throwError "empty initial formula"
  let mut proofs := #[]
  let mut clauses := #[]
  for (witness, literals) in data do
    unless literals.all (fun l => l != 0 && l.natAbs ≤ 8 * width) do
      throwError "DIMACS literal outside the crossing matrix"
    clauses := clauses.push literals
    match leaf (buildClause literals) witness with
    | .ok proof => proofs := proofs.push proof
    | .error message => throwError message
  let trace := trace.trimAsciiStart.toString
  let .success _ steps := Parser.parseLRAT ⟨_, trace.startPos⟩
    | throwError "invalid LRAT"
  let tree ← buildFormulaTree clauses 0 clauses.size
  let witnesses ← buildWitnessProofs p proofs tree
  let proof ← refuteFormula clauses steps tree
  let refute := mkApp2 (mkConst ``D5.S0.Certificates.LRATUnsatisfiable.Refutation.mk) tree.expr proof
  return result tree.expr witnesses refute

declare_syntax_cat shahSevenData
syntax "[" ident,* "]" : shahSevenData

private def dataValue (stx : Syntax) : TermElabM String := do
  match stx with
  | `(shahSevenData| [$names:ident,*]) => do
    let mut parts : List String := []
    for name in names.getElems do
      let declaration ← resolveGlobalConstNoOverload name
      let some (.defnInfo info) := (← getEnv).find? declaration
        | throwErrorAt name "expected a certificate string definition"
      unless info.value.isAppOfArity ``String.join 1 do
        throwErrorAt name "expected a list of literal certificate fragments"
      let mut fragments ← Meta.whnf info.value.appArg!
      let mut reversed := []
      while fragments.isAppOfArity ``List.cons 3 do
        let .lit (.strVal fragment) := fragments.appFn!.appArg!
          | throwErrorAt name "expected a literal certificate fragment"
        reversed := fragment :: reversed
        fragments ← Meta.whnf fragments.appArg!
      unless fragments.isAppOfArity ``List.nil 1 do
        throwErrorAt name "invalid certificate fragment list"
      let value := String.join reversed.reverse
      parts := value :: parts
    return String.join parts.reverse
  | _ => throwError "expected certificate data"

elab "shah_seven_lrat" a:num b:num certificate:shahSevenData trace:shahSevenData : term => do
  let rows := toExpr a.getNat
  let columns := toExpr b.getNat
  replay 12 (mkApp2 (mkConst ``MarkedClause) rows columns) (markedLeaf rows columns)
    (mkApp5 (mkConst ``not_avoidingMatrix_of_refutation) rows columns)
    (← dataValue certificate) (← dataValue trace)

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
