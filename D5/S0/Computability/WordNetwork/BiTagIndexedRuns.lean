/- GID: D5/S0/Computability/WordNetwork/BiTagIndexedRuns
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagIndexedRuns
   mirror-E: none(waiver:finite-indexed-tape-semantics)
   anchors: [mathlib/module/Mathlib.Data.List.OfFn]
   utility: none
   digest: Indexed tape blocks preserve the complete bi-tag load and every finite word-network run. -/

module

public import D5.S0.Computability.WordNetwork.BiTagCompressedTape
import Lean.Elab.Tactic.Omega
import Mathlib.Data.List.OfFn

set_option autoImplicit false

@[expose] public section

namespace D5.S0.Computability.WordNetwork.BiTagIndexedRuns

open BiTagCompressedTape

/-- Each indexed block already contains a nonempty first run. -/
structure Block where
  first : Run
  rest : Side

def Block.expand (block : Block) : List Word := Side.expand (block.first :: block.rest)

structure Blocks where
  count : Nat
  blockAt : Fin count → Block

def Blocks.expand (blocks : Blocks) (start : Nat) : List Word :=
  ((List.ofFn blocks.blockAt).drop start).flatMap Block.expand

protected def Blocks.singleton (b : Block) : Blocks := ⟨1, fun _ => b⟩

protected def Blocks.empty : Blocks := ⟨0, Fin.elim0⟩

protected def Blocks.append (left right : Blocks) : Blocks :=
  ⟨left.count + right.count, Fin.addCases left.blockAt right.blockAt⟩

private theorem Blocks.expand_append (left right : Blocks) :
    (left.append right).expand 0 = left.expand 0 ++ right.expand 0 := by
  simp only [expand, Blocks.append, List.drop_zero, List.ofFn_add, List.flatMap_append,
    Fin.addCases_right]
  have h : (fun i : Fin left.count => Fin.addCases left.blockAt right.blockAt
      (i.castLE (Nat.le_add_right left.count right.count))) = left.blockAt := by
    funext i
    exact Fin.addCases_left i
  rw [h]

/-- The already opened runs precede the finite sequence of unopened blocks. -/
structure Cursor where
  ready : Side
  blocks : Blocks
  start : Nat

namespace Cursor

def expand (c : Cursor) : List Word := c.ready.expand ++ c.blocks.expand c.start

/-- Read and consume the first represented cell, if present. With an empty
ready prefix, compute exactly the first unopened block and keep the rest indexed. -/
def pop (c : Cursor) : Option (Word × Cursor) :=
  match c.ready with
  | r :: next => some (r.word, ⟨Side.tail (r :: next), c.blocks, c.start⟩)
  | [] =>
    if bound : c.start < c.blocks.count then
      let block := c.blocks.blockAt ⟨c.start, bound⟩
      some (block.first.word,
        ⟨Side.tail (block.first :: block.rest), c.blocks, c.start + 1⟩)
    else none

def take : Nat → Cursor → List Word
  | 0, _ => []
  | n + 1, c =>
    match c.pop with
    | none => []
    | some (word, next) => word :: take n next

protected def cons (word : Word) (c : Cursor) : Cursor :=
  ⟨Side.cons word c.ready, c.blocks, c.start⟩

protected def headTail (c : Cursor) : Word × Cursor :=
  c.pop.getD (0, c)

private theorem expanded_head_run (r : Run) (rest : Side) :
    Side.expand (r :: rest) = r.word :: Side.expand (Side.tail (r :: rest)) := by
  cases r with
  | mk word extra => cases extra <;> rfl

private theorem expand_pop_exact (c : Cursor) :
    match c.pop with
    | none => c.expand = []
    | some (word, next) => c.expand = word :: next.expand := by
  rcases c with ⟨ready, blocks, start⟩
  cases ready with
  | nil =>
    by_cases live : start < blocks.count
    · simp only [pop, dite_eq_left live]
      have present : start < (List.ofFn blocks.blockAt).length := by simpa using live
      simp only [expand, Blocks.expand, Side.expand, List.nil_append]
      rw [List.drop_eq_getElem_cons present]
      simp only [List.getElem_ofFn, List.flatMap_cons, Block.expand]
      exact congrArg (· ++ ((List.ofFn blocks.blockAt).drop (start + 1)).flatMap Block.expand)
        (expanded_head_run (blocks.blockAt ⟨start, live⟩).first (blocks.blockAt ⟨start, live⟩).rest)
    · simp only [pop, dite_eq_right live]
      have absent : (List.ofFn blocks.blockAt).length ≤ start := by
        simpa using Nat.le_of_not_gt live
      simp only [expand, Blocks.expand, Side.expand, List.nil_append,
        List.drop_of_length_le absent, List.flatMap_nil]
  | cons r rest =>
    simp only [pop, expand]
    exact congrArg (· ++ blocks.expand start) (expanded_head_run r rest)

/-- Reading and consuming the first represented cell agrees with the exact
finite list, including the difference between absence and explicit blank. -/
theorem expand_pop (c : Cursor) :
    (c.pop.map fun out => (out.1, out.2.expand)) =
      c.expand.head?.map (fun word => (word, c.expand.tail)) := by
  have h := expand_pop_exact c
  cases popped : c.pop with
  | none =>
    rw [popped] at h
    rw [h]
    rfl
  | some out =>
    rw [popped] at h
    rw [h]
    rfl

private theorem expand_cons (word : Word) (c : Cursor) :
    (c.cons word).expand = word :: c.expand := by
  rcases c with ⟨ready, blocks, start⟩
  cases ready with
  | nil => rfl
  | cons first rest =>
    obtain ⟨old, extra⟩ := first
    by_cases same : old = word
    · subst old
      simp [Cursor.cons, Side.cons, expand, Side.expand, List.replicate_succ]
    · simp [Cursor.cons, Side.cons, expand, Side.expand, same]

private theorem expand_headTail (c : Cursor) :
    (c.headTail.1, c.headTail.2.expand) = (c.expand.headD 0, c.expand.tail) := by
  have exact := expand_pop_exact c
  unfold Cursor.headTail
  cases result : c.pop with
  | none =>
    rw [result] at exact
    simp [exact]
  | some out =>
    rw [result] at exact
    rw [exact]
    rfl

end Cursor

/-- After reversing the production side, the last A-rule list is nearest the
head, after the optional spacer cells. Read its blocks by increasing letter index. -/
def rulePrefix (q : Nat) : Cursor :=
  ⟨[⟨3, 2⟩], ⟨q, fun a =>
    ⟨⟨3, 0⟩, [⟨2, 12 * a.val + 1⟩, ⟨3, 4⟩] ++
      (if a.val + 1 < q then [⟨3, 1⟩] else [])⟩⟩, 0⟩

private theorem intercalate_append_single {α : Type} (sep : List α)
    (xs : List (List α)) (x : List α) (nonempty : xs ≠ []) :
    sep.intercalate (xs ++ [x]) = sep.intercalate xs ++ sep ++ x := by
  induction xs with
  | nil => exact (nonempty rfl).elim
  | cons y ys ih =>
    cases ys with
    | nil => simp
    | cons z zs =>
      have rest := ih (by simp)
      simp only [List.cons_append, List.intercalate_cons_cons] at rest ⊢
      rw [rest]
      simp only [List.append_assoc]

private theorem reverse_intercalate {α : Type} (sep : List α) (xs : List (List α)) :
    (sep.intercalate xs).reverse = sep.reverse.intercalate (xs.reverse.map List.reverse) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y ys =>
      simp only [List.intercalate_cons_cons, List.reverse_append, ih, List.reverse_cons,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      have last := intercalate_append_single sep.reverse
        (List.map List.reverse ys.reverse ++ [y.reverse]) x.reverse (by simp)
      rw [← List.append_assoc (List.map List.reverse ys.reverse) [y.reverse] [x.reverse], last]
      simp only [List.append_assoc]

private theorem flatten_indexed_intercalate {α : Type} {n : Nat} (sep : List α)
    (f : Fin n → List α) :
    (List.ofFn (fun i => f i ++ (if i.val + 1 < n then sep else []))).flatten =
      sep.intercalate (List.ofFn f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.ofFn_succ (f := f)]
    have rest := ih (fun i => f i.succ)
    simp only [Fin.val_succ, Nat.succ_lt_succ_iff]
    rw [rest]
    cases n <;> simp [List.ofFn_succ, List.append_assoc]

private def reversedRule (q : Nat) (a : Fin q) : List Word :=
  (BiTagInput.aRule a).reverse.map encodeCell

private theorem reversedRule_shape {q : Nat} (a : Fin q) :
    reversedRule q a = [3] ++ List.replicate (12 * a.val + 2) 2 ++ [3, 3, 3, 3, 3] := by
  simp only [reversedRule, BiTagInput.aRule, List.reverse_append, List.reverse_replicate,
    List.map_append, List.map_replicate]
  rfl

private theorem map_intercalate {α β : Type} (f : α → β) (sep : List α)
    (xs : List (List α)) :
    (sep.intercalate xs).map f = (sep.map f).intercalate (xs.map (List.map f)) := by
  induction xs with
  | nil => rfl
  | cons first rest ih => cases rest <;> simp_all [List.map_append]

/-- The indexed prefix expands to the original final A-rule list in the order
scanned from the head, including each separator and the last three cells. -/
theorem expand_rulePrefix (q : Nat) : (rulePrefix q).expand =
    (([BiTagInput.sep, BiTagInput.sep].intercalate
      ((List.finRange q).reverse.map BiTagInput.aRule) ++
      [BiTagInput.sep, BiTagInput.sep, BiTagInput.sep]).reverse.map encodeCell) := by
  have blocks : (List.ofFn (rulePrefix q).blocks.blockAt).flatMap Block.expand =
      (List.ofFn (fun a : Fin q => reversedRule q a ++ (if a.val + 1 < q then [3, 3] else []))).flatten := by
    change (List.ofFn (fun a : Fin q => (rulePrefix q).blocks.blockAt a)).flatMap Block.expand = _
    simp only [List.flatMap_def, List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext a
    rw [reversedRule_shape]
    by_cases ha : a.val + 1 < q <;> simp [rulePrefix, Block.expand, ha,
      Side.expand, List.replicate_succ, List.append_assoc]
  rw [Cursor.expand, Blocks.expand]
  have start : (rulePrefix q).start = 0 := rfl
  rw [start, List.drop_zero, blocks, flatten_indexed_intercalate]
  rw [List.reverse_append, reverse_intercalate]
  simp only [← List.map_reverse, List.reverse_reverse, List.map_append,
    map_intercalate, List.finRange, List.map_ofFn, Function.comp_def]
  -- The concrete two-cell separator is unchanged by reversal and encoding.
  congr 1

structure IndexedTape where
  left : Cursor
  right : Cursor

def IndexedTape.expand (t : IndexedTape) : Tape := ⟨t.left.expand, t.right.expand⟩

structure IndexedConfig where
  state : Word
  tape : IndexedTape

def IndexedConfig.expand (c : IndexedConfig) : Config := ⟨c.state, c.tape.expand⟩

protected def Block.ofSide (side : Side) (h : side ≠ []) : Block :=
  match side with
  | [] => (h rfl).elim
  | first :: rest => ⟨first, rest⟩

private theorem Block.expand_ofSide (side : Side) (h : side ≠ []) :
    (Block.ofSide side h).expand = Side.expand side := by
  cases side with
  | nil => exact (h rfl).elim
  | cons first rest => rfl

protected def Blocks.ofList {α : Type} (source : List α) (f : α → Block) : Blocks :=
  ⟨source.length, fun i => f source[i.val]⟩

private theorem Blocks.expand_ofList {α : Type} (source : List α) (f : α → Block) :
    (Blocks.ofList source f).expand 0 = source.flatMap (Block.expand ∘ f) := by
  simp only [expand, Blocks.ofList, List.drop_zero]
  change (List.ofFn (f ∘ (fun i : Fin source.length => source[i.val]))).flatMap Block.expand = _
  rw [← List.map_ofFn, List.ofFn_getElem]
  rw [List.flatMap_map]
  rfl

protected def rules (q : Nat) : Blocks :=
  (Blocks.singleton ⟨⟨3, 2⟩, []⟩).append (rulePrefix q).blocks

protected def actionAt {q h : Nat} (p : BiTagInput.Input q h) (i : Fin ((h - 1) * q)) :
    BiTagInput.Production q h :=
    have qPos : 0 < q := by
      cases q with
      | zero => exact (Nat.not_lt_zero _ i.isLt).elim
      | succ q => exact Nat.succ_pos q
    let tag : Fin (h - 1) := ⟨i.val / q, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt)⟩
    let letter : Fin q := ⟨i.val % q, Nat.mod_lt _ qPos⟩
    p.productions tag letter

protected def mixedActions {q h : Nat} (p : BiTagInput.Input q h) : Blocks :=
  ⟨(h - 1) * q, fun i =>
    let action := BiTagIndexedRuns.actionAt p i
    let side := (BiTagCompressedTape.Loader.actionRule action).reverse
    let separator : Side := if i.val + 1 < (h - 1) * q then [⟨3, 0⟩] else []
    Block.ofSide (side ++ separator) (by
      have nonempty : side ≠ [] := by
        intro eq
        have forward := congrArg List.reverse eq
        simp only [side, List.reverse_reverse, List.reverse_nil] at forward
        cases eq : action <;> simp [eq, BiTagCompressedTape.Loader.actionRule, Side.replicate] at forward
      intro eq
      exact nonempty (List.append_eq_nil_iff.mp eq).1)⟩

protected def mixed {q h : Nat} (p : BiTagInput.Input q h) : Blocks :=
  if (h - 1) * q = 0 then Blocks.empty
  else (Blocks.singleton ⟨⟨3, 1⟩, []⟩).append (BiTagIndexedRuns.mixedActions p)

protected def letterBlock {q : Nat} (a : Fin q) : Block :=
  Block.ofSide (BiTagCompressedTape.Loader.aData a) (by
    simp [BiTagCompressedTape.Loader.aData, Side.replicate])

private theorem input_alphabet_pos {q h : Nat} (p : BiTagInput.Input q h) : 0 < q := by
  rcases p.hasLetter with ha | ha
  · cases e : p.beforeTag with
    | nil => exact (ha e).elim
    | cons a _ => exact Nat.zero_lt_of_lt a.isLt
  · cases e : p.afterTag with
    | nil => exact (ha e).elim
    | cons a _ => exact Nat.zero_lt_of_lt a.isLt

protected def tagBlock {q h : Nat} (p : BiTagInput.Input q h) : Block :=
  Block.ofSide (BiTagCompressedTape.Loader.eData q p.tag) (by
    have qPos := input_alphabet_pos p
    have multiple (n : Nat) : 0 < 8 * q * (n + 1) :=
      Nat.mul_pos (Nat.mul_pos (by decide) qPos) (Nat.succ_pos _)
    unfold BiTagCompressedTape.Loader.eData
    split
    · simp [Side.replicate]
    · have positive := multiple p.tag.val
      generalize lengthEq : 8 * q * (p.tag.val + 1) = n at positive ⊢
      cases n with
      | zero => exact (Nat.lt_asymm positive positive).elim
      | succ n => simp [Side.replicate])

/-- Form both original sides from finite ranges. Production actions and word
runs are determined at the requested indices. The two input letter lists
already belong to the original input and supply their finite lengths. -/
def load {q h : Nat} (p : BiTagInput.Input q h) : IndexedConfig :=
  let first := BiTagIndexedRuns.rules q
  let finish := Blocks.singleton ⟨⟨3, 1⟩, [⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩]⟩
  let left := first.append ((BiTagIndexedRuns.mixed p).append (first.append finish))
  let right := (Blocks.ofList p.beforeTag BiTagIndexedRuns.letterBlock).append
    ((Blocks.singleton (BiTagIndexedRuns.tagBlock p)).append
      ((Blocks.ofList p.afterTag BiTagIndexedRuns.letterBlock).append
      (Blocks.singleton ⟨⟨1, 0⟩, []⟩)))
  ⟨⟨biTagReference.start.val, Nat.lt_of_lt_of_le biTagReference.start.isLt (by decide)⟩,
    ⟨⟨Side.replicate 2 (2 * p.spacerBlocks), left, 0⟩, ⟨[], right, 0⟩⟩⟩

private theorem expand_side_append (left right : Side) :
    Side.expand (left ++ right) = Side.expand left ++ Side.expand right := by
  induction left with
  | nil => rfl
  | cons first rest ih => cases first; simp [Side.expand, ih, List.append_assoc]

private theorem expand_side_reverse (side : Side) :
    Side.expand side.reverse = (Side.expand side).reverse := by
  induction side with
  | nil => rfl
  | cons first rest ih =>
    cases first
    simp [List.reverse_cons, expand_side_append, ih, Side.expand, List.reverse_append]

private theorem expand_side_replicate (w : Word) (n : Nat) :
    Side.expand (Side.replicate w n) = List.replicate n w := by
  cases n <;> simp [Side.replicate, Side.expand]

private theorem mixedAction_expand {q h : Nat} (p : BiTagInput.Input q h)
    (i : Fin ((h - 1) * q)) :
    ((BiTagIndexedRuns.mixedActions p).blockAt i).expand =
      ((BiTagInput.actionRule (BiTagIndexedRuns.actionAt p i)).reverse.map encodeCell) ++
        (if i.val + 1 < (h - 1) * q then [3] else []) := by
  simp only [BiTagIndexedRuns.mixedActions, Block.expand_ofSide, expand_side_append, expand_side_reverse,
    List.map_reverse]
  congr 1
  · congr 1
    cases BiTagIndexedRuns.actionAt p i <;>
      (simp only [Loader.actionRule, BiTagInput.actionRule, expand_side_append, expand_side_replicate,
        List.map_append, List.map_replicate, List.map_cons, List.map_nil]; rfl)
  · split <;> rfl

private def oldMixed {q h : Nat} (p : BiTagInput.Input q h) :=
  (List.finRange (h - 1)).reverse.flatMap fun tag =>
    (List.finRange q).reverse.map fun letter => BiTagInput.actionRule (p.productions tag letter)

private theorem oldMixed_length {q h : Nat} (p : BiTagInput.Input q h) :
    (oldMixed p).length = (h - 1) * q := by
  simp [oldMixed, List.length_flatMap, List.map_const', List.sum_replicate_nat]

private theorem map_reversed_mixed {q h : Nat} (p : BiTagInput.Input q h) :
    (oldMixed p).reverse.map (fun w => w.reverse.map encodeCell) =
      List.ofFn (fun i : Fin ((h - 1) * q) =>
        (BiTagInput.actionRule (BiTagIndexedRuns.actionAt p i)).reverse.map encodeCell) := by
  rw [List.ofFn_mul]
  simp only [oldMixed, List.reverse_flatMap, List.reverse_reverse, ← List.map_reverse, List.map_flatMap,
    Function.comp_def, List.map_map]
  simp only [List.flatMap_def, List.finRange, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext tag
  simp only [Function.comp_def]
  apply congrArg List.ofFn
  funext letter
  simp only [BiTagIndexedRuns.actionAt]
  have positive := Nat.zero_lt_of_lt letter.isLt
  have quotient : (tag.val * q + letter.val) / q = tag.val := by
    rw [Nat.add_comm, Nat.mul_comm tag.val, Nat.add_mul_div_left _ _ positive,
      Nat.div_eq_of_lt letter.isLt, Nat.zero_add]
  have remainder : (tag.val * q + letter.val) % q = letter.val := by
    rw [Nat.add_comm, Nat.mul_comm tag.val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt letter.isLt]
  have same : p.productions ⟨_, Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]
      exact (Nat.add_lt_add_left letter.isLt _).trans_le (by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right q tag.isLt))⟩ ⟨_, Nat.mod_lt _ positive⟩ =
      p.productions tag letter :=
    congrArg₂ p.productions (Fin.ext quotient) (Fin.ext remainder)
  exact congrArg (fun action => (BiTagInput.actionRule action).reverse.map encodeCell) same.symm

private theorem rules_expand (q : Nat) : (BiTagIndexedRuns.rules q).expand 0 =
    (([BiTagInput.sep, BiTagInput.sep].intercalate
      ((List.finRange q).reverse.map BiTagInput.aRule) ++
      [BiTagInput.sep, BiTagInput.sep, BiTagInput.sep]).reverse.map encodeCell) := by
  rw [BiTagIndexedRuns.rules, Blocks.expand_append, ← expand_rulePrefix]
  rfl

private theorem mixedActions_expand {q h : Nat} (p : BiTagInput.Input q h) :
    (BiTagIndexedRuns.mixedActions p).expand 0 =
      [3].intercalate ((oldMixed p).reverse.map (fun w => w.reverse.map encodeCell)) := by
  rw [Blocks.expand, List.drop_zero, List.flatMap_def, List.map_ofFn]
  have blocks : (Block.expand ∘ (BiTagIndexedRuns.mixedActions p).blockAt) =
      fun i => (BiTagInput.actionRule (BiTagIndexedRuns.actionAt p i)).reverse.map encodeCell ++
        (if i.val + 1 < (h - 1) * q then [3] else []) := by
    funext i
    exact mixedAction_expand p i
  rw [blocks]
  change (List.ofFn (fun i : Fin ((h - 1) * q) =>
    (BiTagInput.actionRule (BiTagIndexedRuns.actionAt p i)).reverse.map encodeCell ++
      (if i.val + 1 < (h - 1) * q then [3] else []))).flatten = _
  rw [flatten_indexed_intercalate, ← map_reversed_mixed]

private theorem mixed_expand {q h : Nat} (p : BiTagInput.Input q h) :
    (BiTagIndexedRuns.mixed p).expand 0 =
      ((if (oldMixed p).isEmpty then [] else
        [BiTagInput.sep].intercalate (oldMixed p) ++ [BiTagInput.sep, BiTagInput.sep]).reverse).map encodeCell := by
  have emptyExactly : (oldMixed p).isEmpty = true ↔ (h - 1) * q = 0 := by
    rw [List.isEmpty_iff_length_eq_zero, oldMixed_length]
  unfold BiTagIndexedRuns.mixed
  split
  · rename_i noRules
    rw [ite_eq_left (emptyExactly.mpr noRules)]
    rfl
  · rename_i rulesExist
    rw [ite_eq_right (fun empty => rulesExist (emptyExactly.mp empty)), Blocks.expand_append,
      mixedActions_expand, List.reverse_append, reverse_intercalate, List.map_append, map_intercalate,
      List.map_map]
    rfl

private theorem letter_expand {q : Nat} (a : Fin q) :
    (BiTagIndexedRuns.letterBlock a).expand = (BiTagInput.aData a).map encodeCell := by
  simp only [BiTagIndexedRuns.letterBlock, Block.expand_ofSide, Loader.aData, BiTagInput.aData,
    expand_side_append, expand_side_replicate, List.map_append, List.map_replicate, List.map_cons, List.map_nil]
  rfl

private theorem tag_expand {q h : Nat} (p : BiTagInput.Input q h) :
    (BiTagIndexedRuns.tagBlock p).expand = (BiTagInput.eData q p.tag).map encodeCell := by
  simp only [BiTagIndexedRuns.tagBlock, Block.expand_ofSide, Loader.eData, BiTagInput.eData]
  split <;>
    (simp only [expand_side_append, expand_side_replicate, List.map_append,
      List.map_replicate, List.map_cons, List.map_nil]; rfl)

/-- Indexing the rule table and the data blocks preserves the complete initial
configuration without constructing the expanded production sequence. -/
theorem expand_load {q h : Nat} (p : BiTagInput.Input q h) :
    (load p).expand = encodeConfig biTagReference (by decide) (BiTagInput.load p) := by
  simp only [load, IndexedConfig.expand, IndexedTape.expand, Cursor.expand, Blocks.expand_append,
    rules_expand, mixed_expand, expand_side_replicate, Blocks.expand_ofList, Function.comp_def,
    letter_expand, BiTagInput.load, encodeConfig, encodeTape]
  congr 2
  · simp only [BiTagInput.productionTape, oldMixed, List.reverse_append, List.reverse_replicate,
      List.map_append, List.map_replicate, List.append_assoc]
    rfl
  · simp only [BiTagInput.dataTape, List.map_append, List.map_flatMap]
    simp only [Side.expand, List.nil_append]
    have tag : (Blocks.singleton (BiTagIndexedRuns.tagBlock p)).expand 0 =
        (BiTagInput.eData q p.tag).map encodeCell := by
      change (BiTagIndexedRuns.tagBlock p).expand ++ [] = _
      rw [List.append_nil, tag_expand]
    rw [tag]
    simp only [List.append_assoc]
    rfl

inductive IndexedOutcome where
  | next (c : IndexedConfig)
  | halt (decision : Bool) (tape : IndexedTape)
  | invalid (fault : Fault)

def IndexedOutcome.expand : IndexedOutcome → Outcome
  | .next c => .next c.expand
  | .halt b t => .halt b t.expand
  | .invalid f => .invalid f

/-- Run one original transition using only the required cells at the heads. -/
def tick {states : Nat} (p : Program states) (c : IndexedConfig) : IndexedOutcome :=
  if hq : c.state.val < states then
    let scanned := c.tape.right.headTail
    if hs : scanned.1.val < 4 then
      match p.rom[c.state.val][scanned.1.val] with
      | .halt b => .halt b c.tape
      | .move s direction q =>
        let write := Fin.castLE (show 4 ≤ 4096 by decide) s
        let tape := match direction with
          | .stay => ⟨c.tape.left, scanned.2.cons write⟩
          | .left =>
            let fromLeft := c.tape.left.headTail
            ⟨fromLeft.2, (scanned.2.cons write).cons fromLeft.1⟩
          | .right => ⟨c.tape.left.cons write, scanned.2⟩
        .next ⟨⟨q.val, Nat.lt_of_lt_of_le q.isLt p.fits⟩, tape⟩
    else .invalid .symbol
  else .invalid .state

private theorem expand_tick {states : Nat} (p : Program states) (c : IndexedConfig) :
    (tick p c).expand = WordNetwork.tick p c.expand := by
  have leftHead : c.tape.left.headTail.1 = c.tape.left.expand.headD 0 :=
    congrArg Prod.fst (Cursor.expand_headTail c.tape.left)
  have leftTail : c.tape.left.headTail.2.expand = c.tape.left.expand.tail :=
    congrArg Prod.snd (Cursor.expand_headTail c.tape.left)
  have rightHead : c.tape.right.headTail.1 = c.tape.right.expand.headD 0 :=
    congrArg Prod.fst (Cursor.expand_headTail c.tape.right)
  have rightTail : c.tape.right.headTail.2.expand = c.tape.right.expand.tail :=
    congrArg Prod.snd (Cursor.expand_headTail c.tape.right)
  unfold tick WordNetwork.tick
  simp only [IndexedConfig.expand, IndexedTape.expand, Tape.scan, ← rightHead]
  split
  · rename_i stateOk
    split
    · rename_i scanOk
      cases p.rom[c.state.val][c.tape.right.headTail.1.val] with
      | halt b => rfl
      | move s d q =>
        cases d <;> simp only [IndexedOutcome.expand, IndexedConfig.expand, IndexedTape.expand,
          Tape.update, Cursor.expand_cons, leftHead, leftTail, rightTail]
    · rfl
  · rfl

def run {states : Nat} (p : Program states) (fuel : Nat) (c : IndexedConfig) :
    Option (Fault ⊕ (Bool × IndexedTape)) :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match tick p c with
    | .next next => run p n next
    | .halt decision tape => some (.inr (decision, tape))
    | .invalid fault => some (.inl fault)

/-- At every finite budget, expanding an indexed run gives exactly the result
of the original program on both complete lists. -/
theorem expand_run {states : Nat} (p : Program states) (fuel : Nat) (c : IndexedConfig) :
    (run p fuel c).map (Sum.map id (fun out => (out.1, out.2.expand))) =
      WordNetwork.run p fuel c.expand := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [run, WordNetwork.run, ← expand_tick]
    cases tick p c with
    | next c' => exact ih c'
    | halt b t => rfl
    | invalid f => rfl

end D5.S0.Computability.WordNetwork.BiTagIndexedRuns
