/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Replay
   generality: I
   mirror-B: none(waiver:internal-certificate-elaboration)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Kernel proof construction from clause witnesses and Mathlib LRAT traces. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Certificate

/-! The input pairs every initial DIMACS clause with a finite graph or order witness.
The elaborators use Mathlib to check the LRAT steps. They also supply the proof that
each initial clause has its stated semantics by kernel reduction of `decide`. -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open Sat Set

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

local instance : Membership Literal Clause := inferInstanceAs (Membership Literal (List Literal))

private def decideListMem (l : Literal) (c : List Literal) : Decidable (l ∈ c) :=
  inferInstance

local instance clauseDecidableMem (l : Literal) (c : Clause) : Decidable (l ∈ c) :=
  decideListMem l c

private def finVector (m n : ℕ) [NeZero n] (entries : List ℕ) : Fin m → Fin n :=
  fun i => Fin.ofNat n (entries[i.val]?.getD 0)

private def vertex (i : ℕ) : MatrixVertex :=
  if i < 8 then .inl (Fin.ofNat 8 i) else .inr (Fin.ofNat 8 (i - 8))

private def vertexVector (entries : List ℕ) : Fin 7 → MatrixVertex :=
  fun i => vertex (entries[i.val]?.getD 0)

private theorem checkedBipartitePath (c : Clause) (rows cols : List ℕ)
    (ok : let a := finVector 4 8 rows
          let b := finVector 3 6 cols
          decide (Function.Injective a ∧ Function.Injective b ∧
            ∀ i : Fin 3, negativeCrossLiteral (a i.castSucc) (b i) ∈ c ∧
              negativeCrossLiteral (a i.succ) (b i) ∈ c) = true) :
    OrderedBipartiteClause c := by
  simp only [] at ok
  obtain ⟨ha, hb, he⟩ := of_decide_eq_true ok
  exact .graph (.path ⟨_, ha⟩ ⟨_, hb⟩ he)

private theorem checkedBipartiteCycle (c : Clause) (rows cols : List ℕ)
    (ok : let a := finVector 4 8 rows
          let b := finVector 4 6 cols
          decide (Function.Injective a ∧ Function.Injective b ∧
            ∀ i : Fin 4, positiveCrossLiteral (a i) (b i) ∈ c ∧
              positiveCrossLiteral (a (i + 1)) (b i) ∈ c) = true) :
    OrderedBipartiteClause c := by
  simp only [] at ok
  obtain ⟨ha, hb, he⟩ := of_decide_eq_true ok
  exact .graph (.cycle ⟨_, ha⟩ ⟨_, hb⟩ he)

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

private theorem checkedBipartiteRowOrder (c : Clause) (i j k : ℕ)
    (ok : decide (RowOrderClause 0 c (Fin.ofNat 8 i) (Fin.ofNat 8 j) (Fin.ofNat 6 k)) = true) :
    OrderedBipartiteClause c :=
  .row _ _ _ (of_decide_eq_true ok)

private theorem checkedBipartiteColumnOrder (c : Clause) (i j k : ℕ)
    (ok : decide (ColumnOrderClause 0 c (Fin.ofNat 6 i) (Fin.ofNat 6 j) (Fin.ofNat 8 k)) = true) :
    OrderedBipartiteClause c :=
  .column _ _ _ (of_decide_eq_true ok)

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
            5 ≤ (markedOffPath a b p).card ∧
            ∀ k : Fin 6, CheckedCross c (p k.castSucc) (p k.succ)) = true) :
    MarkedClause a b c := by
  simp only [] at ok
  obtain ⟨hp, hstart, hend, hleaves, he⟩ := of_decide_eq_true ok
  exact .path ⟨_, hp⟩ hstart hend ((markedOffPath_card _ _ _).subst hleaves)
    (fun k => (he k).witness)

private theorem checkedMarkedRow (a b : ℕ) (c : Clause) (r : ℕ) (entries : List ℕ)
    (ok : let i := Fin.ofNat 8 r
          let s := (entries.map (Fin.ofNat 8)).toFinset
          decide ((if i.val < a then 5 ≤ s.card else 4 ≤ s.card) ∧
            ∀ j ∈ s, positiveCrossLiteral i j ∈ c) = true) :
    MarkedClause a b c := by
  simp only [] at ok
  obtain ⟨hcard, he⟩ := of_decide_eq_true ok
  exact .row _ (↑_ : Set (Fin 8)) (by simpa only [ncard_coe_finset] using hcard) he

private theorem checkedMarkedRowOrder (a b : ℕ) (c : Clause) (i j k : ℕ)
    (ok : decide (RowOrderClause a c (Fin.ofNat 8 i) (Fin.ofNat 8 j) (Fin.ofNat 8 k)) = true) :
    MarkedClause a b c := by
  obtain ⟨hlt, hm, hp, hi, hj⟩ := of_decide_eq_true ok
  exact .rowOrder _ _ _ hlt hm hp hi hj

private theorem checkedMarkedColumnOrder (a b : ℕ) (c : Clause) (i j k : ℕ)
    (ok : decide (ColumnOrderClause b c (Fin.ofNat 8 i) (Fin.ofNat 8 j) (Fin.ofNat 8 k)) = true) :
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
open Mathlib.Tactic.Sat (buildClause fromLRATAux)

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

private def bipartiteLeaf (c : Expr) (w : List Nat) : Except String Expr :=
  match w with
  | [0, r₀, r₁, r₂, r₃, c₀, c₁, c₂] =>
    pure (mkApp4 (mkConst ``checkedBipartitePath) c (toExpr [r₀, r₁, r₂, r₃])
      (toExpr [c₀, c₁, c₂]) exprTrue)
  | [1, r₀, r₁, r₂, r₃, c₀, c₁, c₂, c₃] =>
    pure (mkApp4 (mkConst ``checkedBipartiteCycle) c (toExpr [r₀, r₁, r₂, r₃])
      (toExpr [c₀, c₁, c₂, c₃]) exprTrue)
  | [2, i, j, k] =>
    pure (mkApp5 (mkConst ``checkedBipartiteRowOrder) c (toExpr i) (toExpr j) (toExpr k) exprTrue)
  | [3, i, j, k] =>
    pure (mkApp5 (mkConst ``checkedBipartiteColumnOrder) c (toExpr i) (toExpr j)
      (toExpr k) exprTrue)
  | _ => throw s!"invalid bipartite witness: {w}"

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

private def replay (width : Nat) (p : Expr)
    (leaf : Expr → List Nat → Except String Expr)
    (result : Expr → Expr → Expr → Expr)
    (certificate trace : String) : TermElabM Expr := do
  let data ← ((certificate.splitOn "\n").filter (· != "")).mapM fun line =>
    match readRow line with
    | .ok row => pure row
    | .error message => throwError message
  let mut proofs := #[]
  let mut rows := #[s!"p cnf {8 * width} {data.length}"]
  for (witness, literals) in data do
    unless literals.all (fun l => l != 0 && l.natAbs ≤ 8 * width) do
      throwError "DIMACS literal outside the crossing matrix"
    rows := rows.push (String.intercalate " " (literals.toList.map toString) ++ " 0")
    match leaf (buildClause literals) witness with
    | .ok proof => proofs := proofs.push proof
    | .error message => throwError message
  let cnf := String.intercalate "\n" rows.toList ++ "\n"
  let (_, context, formula, proof) ← fromLRATAux cnf trace.trimAsciiStart.toString `crossing
  let clausesName ← mkAuxDeclName `crossingClauses
  addDecl <| .thmDecl {
    name := clausesName
    levelParams := []
    type := mkApp2 (mkConst ``Clausewise) p context
    value := buildClausewise p proofs formula 0 proofs.size
  }
  let refute := mkApp2 (mkConst ``D5.S0.Certificates.LRATUnsatisfiable.Refutation.mk) context proof
  return result context (mkConst clausesName) refute

declare_syntax_cat shahReplayText
syntax str : shahReplayText
syntax "[" ident,+ "]" : shahReplayText

-- A partition names literal strings in order. Concatenation retains each byte.
private def readReplayText : TSyntax `shahReplayText → TermElabM String
  | `(shahReplayText| $literal:str) => pure literal.getString
  | `(shahReplayText| [$parts:ident,*]) => do
    let chunks ← parts.getElems.mapM fun part => do
      let name ← resolveGlobalConstNoOverload part
      let some (.defnInfo { value := .lit (.strVal bytes), .. }) := (← getEnv).find? name
        | throwErrorAt part "expected a definition containing a literal certificate string"
      return bytes
    return String.join chunks.toList
  | input => throwErrorAt input "expected literal certificate data"

/-- Elaborate the bipartite alternative from its initial-clause witnesses and LRAT trace. -/
elab "shah_bipartite_lrat" certificate:shahReplayText trace:shahReplayText : term => do
  replay 6 (mkConst ``OrderedBipartiteClause) bipartiteLeaf
    (mkApp3 (mkConst ``bipartiteAlternative_of_ordered_refutation))
    (← readReplayText certificate) (← readReplayText trace)

/-- Elaborate a marked matrix exclusion from its initial-clause witnesses and LRAT trace. -/
elab "shah_marked_lrat" a:num b:num certificate:shahReplayText trace:shahReplayText : term => do
  let rows := toExpr a.getNat
  let columns := toExpr b.getNat
  replay 8 (mkApp2 (mkConst ``MarkedClause) rows columns) (markedLeaf rows columns)
    (mkApp5 (mkConst ``not_avoidingMatrix_of_refutation) rows columns)
    (← readReplayText certificate) (← readReplayText trace)

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
