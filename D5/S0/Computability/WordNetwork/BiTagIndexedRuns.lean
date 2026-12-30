/- GID: D5/S0/Computability/WordNetwork/BiTagIndexedRuns
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagIndexedRuns
   mirror-E: none(waiver:finite-indexed-tape-semantics)
   anchors: []
   utility: none
   digest: A finite index range can supply one tape block without materializing the remaining blocks. -/

module

public import D5.S0.Computability.WordNetwork.BiTagCompressedTape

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

end D5.S0.Computability.WordNetwork.BiTagIndexedRuns
