/- GID: D5/S0/Computability/WordNetwork/BiTagPhases
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagPhases
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count marked-symbol indexing and parity-based restoration for the literal six-state bi-tag table. -/

import D5.S0.Computability.WordNetwork.Simulation
import D5.S0.Computability.BinaryMachine.TapeEquiv
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.BiTagPhases

open BiTagInput

abbrev Configuration := Complexity.Config biTagReference

/-- Follow exactly the requested number of continuing transitions. This
fails if a halting instruction is encountered within those transitions. -/
def afterMoves : Nat → Configuration → Option Configuration
  | 0, c => some c
  | n + 1, c =>
    match Complexity.step biTagReference c with
    | .inl _ => none
    | .inr next => afterMoves n next

theorem afterMoves_add {m n : Nat} {c middle last : Configuration}
    (first : afterMoves m c = some middle) (second : afterMoves n middle = some last) :
    afterMoves (m + n) c = some last := by
  induction m generalizing c with
  | zero =>
    have heq : c = middle := Option.some.inj first
    subst c
    simpa using second
  | succ m ih =>
    cases hs : Complexity.step biTagReference c with
    | inl result => simp [afterMoves, hs] at first
    | inr next =>
      rw [Nat.succ_add, afterMoves, hs]
      exact ih (by simpa [afterMoves, hs] using first)

/-- Every successful counted continuation leaves later observations unchanged
when used as a prefix of a run. -/
theorem run_after_moves {n : Nat} {c next : Configuration} (fuel : Nat)
    (h : afterMoves n c = some next) :
    Complexity.run biTagReference (n + fuel) c = Complexity.run biTagReference fuel next := by
  induction n generalizing c with
  | zero =>
    have hc : c = next := Option.some.inj h
    subst c
    simp
  | succ n ih =>
    rw [Nat.succ_add, Complexity.run_succ]
    cases hs : Complexity.step biTagReference c with
    | inl result => simp [afterMoves, hs] at h
    | inr nextState => exact ih (by simpa [afterMoves, hs] using h)

/-- A certified prefix of continuing moves cannot already have halted. -/
theorem run_none_before {n fuel : Nat} {c next : Configuration}
    (h : afterMoves n c = some next) (le : fuel ≤ n) :
    Complexity.run biTagReference fuel c = none := by
  have completes : Complexity.run biTagReference n c = none := by
    simpa [Complexity.run] using (run_after_moves 0 h)
  cases hv : Complexity.run biTagReference fuel c with
  | none => rfl
  | some observation =>
    have hall := Complexity.run_add biTagReference fuel (n - fuel) c observation hv
    rw [Nat.add_sub_of_le le, completes] at hall
    cases hall

private def ConfigEquivalent (a b : Configuration) : Prop :=
  a.state = b.state ∧ a.tape.Equivalent b.tape

private theorem step_equivalent {a b c : Configuration}
    (h : ConfigEquivalent a b) (hs : Complexity.step biTagReference a = .inr c) :
    ∃ d, Complexity.step biTagReference b = .inr d ∧ ConfigEquivalent c d := by
  rcases a with ⟨qa, ta⟩
  rcases b with ⟨qb, tb⟩
  rcases h with ⟨same, tape⟩
  change qa = qb at same
  subst qb
  change ta.Equivalent tb at tape
  simp only [Complexity.step] at hs ⊢
  rw [← tape.read]
  cases op : biTagReference.code qa ta.read with
  | halt flag => simp [op] at hs
  | step letter direction next =>
    simp only [op, Sum.inr.injEq] at hs
    subst c
    exact ⟨⟨next, (tb.write letter).move direction⟩, rfl, rfl, (tape.write letter).move direction⟩

/-- The same finite continuing path exists on equivalent tapes. Each
configuration agrees at every tape offset, regardless of exterior blanks. -/
theorem afterMoves_equivalent {n : Nat} {a b c : Configuration}
    (h : ConfigEquivalent a b) (run : afterMoves n a = some c) :
    ∃ d, afterMoves n b = some d ∧ ConfigEquivalent c d := by
  induction n generalizing a b with
  | zero =>
    have eq : a = c := Option.some.inj run
    subst a
    exact ⟨b, rfl, h⟩
  | succ n ih =>
    cases step : Complexity.step biTagReference a with
    | inl result => simp [afterMoves, step] at run
    | inr a' =>
      have rest : afterMoves n a' = some c := by simpa only [afterMoves, step] using run
      obtain ⟨b', hstep, same⟩ := step_equivalent h step
      obtain ⟨d, hr, reply⟩ := ih same rest
      exact ⟨d, by simpa only [afterMoves, hstep] using hr, reply⟩

/-- In u1, the leftward indexing pass changes the consecutive green
symbols to binary zero and stops scanning the next boundary cell. -/
theorem index_left (n : Nat) (boundary : Complexity.Symbol)
    (left right : List Complexity.Symbol) :
    afterMoves (n + 1) ⟨0, ⟨List.replicate n g ++ boundary :: left, g :: right⟩⟩ =
      some ⟨0, ⟨left, boundary :: (List.replicate (n + 1) b ++ right)⟩⟩ := by
  induction n generalizing right with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (a := g), List.replicate_succ' (a := b), List.append_assoc]
    exact ih (b :: right)

/-- In u2, each zero is marked green while scanning right. The next cell
after the run is left for the instruction selection at the boundary. -/
theorem index_right (n : Nat) (left right : List Complexity.Symbol) :
    afterMoves n ⟨1, ⟨left, List.replicate n b ++ right⟩⟩ =
      some ⟨1, ⟨List.replicate n g ++ left, right⟩⟩ := by
  induction n generalizing left with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (a := b), List.replicate_succ' (a := g), List.append_assoc]
    exact ih (g :: left)

/-- Consume one data bit against the next separator after a green block.
The returning pass changes the traversed block back to green and the
separator records the used index as a blank. -/
theorem index_one_divider (n : Nat) (left right : List Complexity.Symbol) :
    afterMoves (2 * n + 3) ⟨0, ⟨List.replicate n g ++ sep :: left, b :: right⟩⟩ =
      some ⟨0, ⟨g :: (List.replicate n g ++ .blank :: left), right⟩⟩ := by
  cases n with
  | zero => rfl
  | succ n =>
    have start :
        afterMoves 1 ⟨0, ⟨List.replicate (n + 1) g ++ sep :: left, b :: right⟩⟩ =
          some ⟨0, ⟨List.replicate n g ++ sep :: left, g :: g :: right⟩⟩ := rfl
    have across := index_left n sep left (g :: right)
    have turn :
        afterMoves 1 ⟨0, ⟨left, sep :: (List.replicate (n + 1) b ++ g :: right)⟩⟩ =
          some ⟨1, ⟨.blank :: left, List.replicate (n + 1) b ++ g :: right⟩⟩ := rfl
    have back := index_right (n + 1) (.blank :: left) (g :: right)
    have done :
        afterMoves 1 ⟨1, ⟨List.replicate (n + 1) g ++ .blank :: left, g :: right⟩⟩ =
          some ⟨0, ⟨g :: (List.replicate (n + 1) g ++ .blank :: left), right⟩⟩ := rfl
    have trace := afterMoves_add start
      (afterMoves_add across (afterMoves_add turn (afterMoves_add back done)))
    have time : 1 + (n + 1 + (1 + (n + 1 + 1))) = 2 * (n + 1) + 3 := by omega
    simpa only [time] using trace

private def indexedSymbol : Complexity.Symbol → Complexity.Symbol
  | .blank => sep
  | _ => b

private def atIndexLeft (used left right : List Complexity.Symbol) : Configuration :=
  match used with
  | [] => ⟨0, ⟨left, sep :: right⟩⟩
  | a :: rest => ⟨0, ⟨rest ++ sep :: left, a :: right⟩⟩

private theorem cross_used_left (used left right : List Complexity.Symbol)
    (valid : ∀ a ∈ used, a = g ∨ a = .blank) :
    afterMoves used.length (atIndexLeft used left right) =
      some ⟨0, ⟨left, sep :: (used.reverse.map indexedSymbol ++ right)⟩⟩ := by
  induction used generalizing right with
  | nil => rfl
  | cons a used ih =>
    have transition :
        Complexity.step biTagReference (atIndexLeft (a :: used) left right) =
          .inr (atIndexLeft used left (indexedSymbol a :: right)) := by
      rcases valid a (by simp) with rfl | rfl <;> cases used <;> rfl
    rw [List.length_cons, afterMoves, transition]
    have tail := ih (indexedSymbol a :: right) (fun x hx => valid x (List.mem_cons_of_mem a hx))
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using tail

private theorem cross_used_right (used left right : List Complexity.Symbol)
    (valid : ∀ a ∈ used, a = g ∨ a = .blank) :
    afterMoves used.length ⟨1, ⟨left, used.map indexedSymbol ++ right⟩⟩ =
      some ⟨1, ⟨used.reverse ++ left, right⟩⟩ := by
  induction used generalizing left with
  | nil => rfl
  | cons a used ih =>
    have transition :
        Complexity.step biTagReference ⟨1, ⟨left, (a :: used).map indexedSymbol ++ right⟩⟩ =
          .inr ⟨1, ⟨a :: left, used.map indexedSymbol ++ right⟩⟩ := by
      rcases valid a (by simp) with rfl | rfl <;> rfl
    rw [List.length_cons, afterMoves, transition]
    simpa [List.reverse_cons, List.append_assoc] using
      (ih (a :: left) (fun x hx => valid x (List.mem_cons_of_mem a hx)))

/-- A production divider can be indexed through green bits and previously
used dividers. The return scan restores the whole intervening segment. -/
theorem index_next_divider (used left right : List Complexity.Symbol)
    (valid : ∀ a ∈ used, a = g ∨ a = .blank) :
    afterMoves (2 * used.length + 3) ⟨0, ⟨used ++ sep :: left, b :: right⟩⟩ =
      some ⟨0, ⟨g :: (used ++ .blank :: left), right⟩⟩ := by
  have start : afterMoves 1 ⟨0, ⟨used ++ sep :: left, b :: right⟩⟩ =
      some (atIndexLeft used left (g :: right)) := by
    cases used <;> rfl
  have across := cross_used_left used left (g :: right) valid
  have turn :
      afterMoves 1 ⟨0, ⟨left, sep :: (used.reverse.map indexedSymbol ++ g :: right)⟩⟩ =
        some ⟨1, ⟨.blank :: left, used.reverse.map indexedSymbol ++ g :: right⟩⟩ := rfl
  have validReverse : ∀ a ∈ used.reverse, a = g ∨ a = .blank :=
    fun a ha => valid a (List.mem_reverse.mp ha)
  have back :
      afterMoves used.length ⟨1, ⟨.blank :: left, used.reverse.map indexedSymbol ++ g :: right⟩⟩ =
        some ⟨1, ⟨used ++ .blank :: left, g :: right⟩⟩ := by
    simpa only [List.length_reverse, List.reverse_reverse] using
      (cross_used_right used.reverse (.blank :: left) (g :: right) validReverse)
  have finish : afterMoves 1 ⟨1, ⟨used ++ .blank :: left, g :: right⟩⟩ =
      some ⟨0, ⟨g :: (used ++ .blank :: left), right⟩⟩ := rfl
  have trace := afterMoves_add start
    (afterMoves_add across (afterMoves_add turn (afterMoves_add back finish)))
  have ticks : 1 + (used.length + (1 + (used.length + 1))) = 2 * used.length + 3 := by omega
  simpa only [ticks] using trace

private def dividers (left : List Complexity.Symbol) :
    List (List Complexity.Symbol) → List Complexity.Symbol
  | [] => left
  | block :: blocks => block ++ sep :: dividers left blocks

private def extendUsed (used block : List Complexity.Symbol) : List Complexity.Symbol :=
  g :: (used ++ .blank :: block)

private def covered (used : List Complexity.Symbol) :
    List (List Complexity.Symbol) → List Complexity.Symbol
  | [] => extendUsed used []
  | block :: blocks => covered (extendUsed used block) blocks

private def indexTicks (used : List Complexity.Symbol) : List (List Complexity.Symbol) → Nat
  | [] => 2 * used.length + 3
  | block :: blocks => (2 * used.length + 3) + indexTicks (extendUsed used block) blocks

/-- Consume exactly one input bit per divider, including when consecutive
divider cells have no green symbols between them. The count covers every
leftward search and its restoring return scan. -/
theorem index_production_prefix (blocks : List (List Complexity.Symbol))
    (used left right : List Complexity.Symbol) (valid : ∀ a ∈ used, a = g ∨ a = .blank)
    (green : ∀ block ∈ blocks, ∀ a ∈ block, a = g) :
    afterMoves (indexTicks used blocks)
        ⟨0, ⟨used ++ sep :: dividers left blocks,
          List.replicate (blocks.length + 1) b ++ right⟩⟩ =
      some ⟨0, ⟨covered used blocks ++ left, right⟩⟩ := by
  induction blocks generalizing used with
  | nil =>
    simpa only [covered, indexTicks, dividers, extendUsed, List.length_nil, Nat.zero_add,
      List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc]
      using index_next_divider used left right valid
  | cons block blocks ih =>
    have first := index_next_divider used (dividers left (block :: blocks))
      (List.replicate (blocks.length + 1) b ++ right) valid
    have more : ∀ a ∈ extendUsed used block, a = g ∨ a = .blank := by
      intro a ha
      simp only [extendUsed, List.mem_cons, List.mem_append] at ha
      rcases ha with h | h | h | h
      · exact Or.inl h
      · exact valid a h
      · exact Or.inr h
      · exact Or.inl (green block List.mem_cons_self a h)
    have remaining := ih (extendUsed used block) more
      (fun next hn => green next (List.mem_cons_of_mem block hn))
    have first' :
        afterMoves (2 * used.length + 3)
          ⟨0, ⟨used ++ sep :: dividers left (block :: blocks),
            List.replicate ((block :: blocks).length + 1) b ++ right⟩⟩ =
          some ⟨0, ⟨extendUsed used block ++ sep :: dividers left blocks,
            List.replicate (blocks.length + 1) b ++ right⟩⟩ := by
      simpa only [List.length_cons, List.replicate_succ, List.cons_append, dividers, extendUsed,
        List.append_assoc] using first
    exact afterMoves_add first' remaining

/-- Each pair of zeros restores two green symbols and returns from
the u5/u6 alternation to u5. -/
theorem restore_pairs (n : Nat) (left right : List Complexity.Symbol) :
    afterMoves (n * 2) ⟨4, ⟨left, List.replicate (n * 2) b ++ right⟩⟩ =
      some ⟨4, ⟨List.replicate (n * 2) g ++ left, right⟩⟩ := by
  induction n generalizing left with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul]
    have expandRight :
        List.replicate (n * 2 + 2) b ++ right = b :: b :: (List.replicate (n * 2) b ++ right) := by
      rfl
    have expandLeft :
        List.replicate (n * 2 + 2) g ++ left = List.replicate (n * 2) g ++ g :: g :: left := by
      rw [← List.replicate_append_replicate, List.append_assoc]
      rfl
    rw [expandRight, expandLeft, Nat.add_comm (n * 2) 2]
    have two : afterMoves 2 ⟨4, ⟨left, b :: b :: (List.replicate (n * 2) b ++ right)⟩⟩ =
        some ⟨4, ⟨g :: g :: left, List.replicate (n * 2) b ++ right⟩⟩ := rfl
    exact afterMoves_add two (ih (g :: g :: left))

/-- After an odd zero block, restoration recognizes the delimiter in u6
and places the head one cell to its right in u1. -/
theorem restore_delimiter (n : Nat) (left right : List Complexity.Symbol) :
    afterMoves (n * 2 + 2) ⟨4, ⟨left, List.replicate (n * 2) b ++ b :: sep :: right⟩⟩ =
      some ⟨0, ⟨g :: g :: (List.replicate (n * 2) g ++ left), right⟩⟩ := by
  have tail : afterMoves 2 ⟨4, ⟨List.replicate (n * 2) g ++ left, b :: sep :: right⟩⟩ =
      some ⟨0, ⟨g :: g :: (List.replicate (n * 2) g ++ left), right⟩⟩ := rfl
  exact afterMoves_add (restore_pairs n left (b :: sep :: right)) tail

private def evenBlocks (bit : Complexity.Symbol) (ns : List Nat)
    (right : List Complexity.Symbol) : List Complexity.Symbol :=
  match ns with
  | [] => right
  | n :: rest => List.replicate (n * 2) bit ++ sep :: evenBlocks bit rest right

private def restoredLeft (ns : List Nat) (left : List Complexity.Symbol) :
    List Complexity.Symbol :=
  match ns with
  | [] => left
  | n :: rest => restoredLeft rest (sep :: (List.replicate (n * 2) g ++ left))

private def evenFuel : List Nat → Nat
  | [] => 0
  | n :: rest => n * 2 + 1 + evenFuel rest

private theorem restore_even (ns : List Nat) (left right : List Complexity.Symbol) :
    afterMoves (evenFuel ns) ⟨4, ⟨left, evenBlocks b ns right⟩⟩ =
      some ⟨4, ⟨restoredLeft ns left, right⟩⟩ := by
  induction ns generalizing left with
  | nil => rfl
  | cons n ns ih =>
    have through := restore_pairs n left (sep :: evenBlocks b ns right)
    have divider :
        afterMoves 1 ⟨4, ⟨List.replicate (n * 2) g ++ left, sep :: evenBlocks b ns right⟩⟩ =
          some ⟨4, ⟨sep :: (List.replicate (n * 2) g ++ left), evenBlocks b ns right⟩⟩ := rfl
    exact afterMoves_add (afterMoves_add through divider)
      (ih (sep :: (List.replicate (n * 2) g ++ left)))

/-- An arbitrary list of even production blocks is restored before the
odd delimiter switches the actual table back to u1. -/
theorem restore_production_prefix (ns : List Nat) (n : Nat)
    (left right : List Complexity.Symbol) :
    afterMoves (evenFuel ns + (n * 2 + 2))
        ⟨4, ⟨left, evenBlocks b ns (List.replicate (n * 2) b ++ b :: sep :: right)⟩⟩ =
      some ⟨0, ⟨g :: g :: (List.replicate (n * 2) g ++ restoredLeft ns left), right⟩⟩ :=
  afterMoves_add (restore_even _ _ _) (restore_delimiter _ _ _)

private def printLeftStart (symbols left : List Complexity.Symbol) (boundary : Complexity.Symbol)
    (right : List Complexity.Symbol) : Configuration :=
  match symbols with
  | [] => ⟨2, ⟨left, boundary :: right⟩⟩
  | a :: rest => ⟨2, ⟨rest ++ boundary :: left, a :: right⟩⟩

private def printLeftLetter : Complexity.Symbol → Complexity.Symbol
  | .blank => sep
  | _ => b

/-- The u3 leftward pass restores temporarily blank delimiters and marks
the green bits. Its next instruction observes the first boundary cell. -/
theorem print_left_prefix (symbols left : List Complexity.Symbol) (boundary : Complexity.Symbol)
    (right : List Complexity.Symbol)
    (scannable : ∀ a ∈ symbols, a = g ∨ a = .blank) :
    afterMoves symbols.length (printLeftStart symbols left boundary right) =
      some ⟨2, ⟨left, boundary :: (symbols.reverse.map printLeftLetter ++ right)⟩⟩ := by
  induction symbols generalizing right with
  | nil => rfl
  | cons a rest ih =>
    have next : Complexity.step biTagReference (printLeftStart (a :: rest) left boundary right) =
        .inr (printLeftStart rest left boundary (printLeftLetter a :: right)) := by
      have ha := scannable a (by simp)
      rcases ha with rfl | rfl <;> cases rest <;> rfl
    rw [List.length_cons, afterMoves, next]
    have tail := ih (printLeftLetter a :: right)
      (fun x hx => scannable x (List.mem_cons_of_mem a hx))
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using tail

/-- If the printing scan reaches the left sentinel, the two remaining moves
lead to the unique halt. The entire rewritten region remains on the right. -/
theorem halt_after_print_prefix (symbols left right : List Complexity.Symbol)
    (scannable : ∀ a ∈ symbols, a = g ∨ a = .blank) :
    Complexity.run biTagReference (symbols.length + 3)
        (printLeftStart symbols (g :: .blank :: left) b right) =
      some (true, ⟨left, .blank :: b :: b :: (symbols.reverse.map printLeftLetter ++ right)⟩) := by
  rw [run_after_moves 3 (print_left_prefix symbols (g :: .blank :: left) b right scannable)]
  rfl

/-- A letter on the left of the source tag is ordinary or still has the
extended second-letter encoding. Either form denotes the same letter. -/
def beforeBlock {q : Nat} (h : Nat) (letter : Fin q × Bool) : List Complexity.Symbol :=
  if letter.2 then List.replicate (8 * h * q + 8 * letter.1.val + 5) b ++ [sep]
  else aData letter.1

private def synchronizedConfig {q h : Nat} (p : Input q h)
    (before : List (Fin q × Bool)) (spacers : Nat) : Configuration :=
  ⟨biTagReference.start,
    ⟨(productionTape p ++ List.replicate (2 * spacers) g).reverse,
      before.flatMap (beforeBlock h) ++ eData q p.tag ++ p.afterTag.flatMap aData ++ [b]⟩⟩

/-- A synchronized tape carries the original production table and an even
spacer. The prefix before the tag may contain extended letters. The suffix
after the tag uses the ordinary encoding. -/
def Synchronized {q h : Nat} (p : Input q h) (c : Configuration) : Prop :=
  ∃ before spacers, before.map Prod.fst = p.beforeTag ∧
    ConfigEquivalent c (synchronizedConfig p before spacers)

/-- The actual loader gives a synchronized tape using ordinary letter blocks. -/
theorem load_synchronized {q h : Nat} (p : Input q h) : Synchronized p (load p) := by
  refine ⟨p.beforeTag.map (fun a => (a, false)), p.spacerBlocks, ?_, ?_⟩
  · simp [List.map_map, Function.comp_def]
  · have ordinary (letters : List (Fin q)) :
        (letters.map (fun a => (a, false))).flatMap (beforeBlock h) = letters.flatMap aData := by
      induction letters with
      | nil => rfl
      | cons a tail ih => simp [beforeBlock, ih]
    have eq : load p = synchronizedConfig p (p.beforeTag.map fun a => (a, false)) p.spacerBlocks := by
      simp only [load, synchronizedConfig, dataTape, ordinary]
    rw [← eq]
    exact ⟨rfl, Complexity.Tape.Equivalent.refl _⟩

private def countDividers (xs : List Complexity.Symbol) : Nat :=
  xs.countP fun s => match s with
    | .sep => true
    | _ => false

private theorem countedIntercalate (gap : List Complexity.Symbol)
    (first : List Complexity.Symbol) (rest : List (List Complexity.Symbol)) (count : Nat)
    (each : ∀ row ∈ first :: rest, countDividers row = count) :
    countDividers (gap.intercalate (first :: rest)) + countDividers gap =
      (rest.length + 1) * (count + countDividers gap) := by
  induction rest generalizing first with
  | nil =>
    rw [List.intercalate_singleton, each first List.mem_cons_self]
    simp
  | cons next tail ih =>
    have split := ih next (fun row occurs => each row (List.mem_cons_of_mem first occurs))
    have top := each first List.mem_cons_self
    simp only [List.intercalate_cons_cons, countDividers, List.countP_append,
      List.length_cons, Nat.add_mul, Nat.one_mul] at split top ⊢
    omega

private theorem aRule_dividers {q : Nat} (a : Fin q) : countDividers (aRule a) = 6 := by
  simp [aRule, countDividers, List.countP_replicate]

private theorem actionRule_dividers {q h : Nat} (prod : Production q h) :
    countDividers (actionRule prod) = 7 := by
  cases prod <;> simp [actionRule, countDividers, List.countP_replicate]

private theorem nonempty_count (rows : List (List Complexity.Symbol)) (gap : List Complexity.Symbol)
    (n : Nat) (nonempty : rows ≠ []) (each : ∀ row ∈ rows, countDividers row = n) :
    countDividers (gap.intercalate rows) + countDividers gap =
      rows.length * (n + countDividers gap) := by
  cases rows with
  | nil => exact (nonempty rfl).elim
  | cons first rest => exact countedIntercalate gap first rest n each

/-- With a nonempty nonterminal block, the actual initial left tape has
exactly as many production dividers as the terminal data run has zero bits.
The result counts the two letter sections, the action section, and all
inter-section dividers in the actual loader. -/
theorem load_terminal_divider_count {q h : Nat} (p : Input q h)
    (letters : 0 < q) (tags : 2 ≤ h) :
    countDividers (load p).tape.left = 8 * q * (h + 1) + 5 := by
  let as := (List.finRange q).reverse
  let aRows := as.map aRule
  let eRows := (List.finRange (h - 1)).reverse.flatMap fun tag =>
    as.map fun a => actionRule (p.productions tag a)
  have lena : aRows.length = q := by simp [aRows, as]
  have lene : eRows.length = (h - 1) * q := by
    have rows (tags : List (Fin (h - 1))) :
        (tags.flatMap fun tag => as.map fun a => actionRule (p.productions tag a)).length =
          tags.length * q := by
      induction tags with
      | nil => simp
      | cons t ts ih => simp [List.flatMap_cons, ih, as, Nat.add_mul, Nat.add_comm]
    simpa only [eRows, List.length_reverse, List.length_finRange] using
      rows (List.finRange (h - 1)).reverse
  have aNE : aRows ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at lena
    omega
  have eNE : eRows ≠ [] := by
    have pos := Nat.mul_pos (show 0 < h - 1 by omega) letters
    intro empty
    rw [empty, List.length_nil] at lene
    omega
  have aCount := nonempty_count aRows [sep, sep] 6 aNE (by
    intro row member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
    exact aRule_dividers a)
  have eCount := nonempty_count eRows [sep] 7 eNE (by
    intro row member
    obtain ⟨e, _, around⟩ := List.mem_flatMap.mp member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp around
    exact actionRule_dividers (p.productions e a))
  let aBody := List.intercalate [sep, sep] aRows ++ [sep, sep, sep]
  let eBody := List.intercalate [sep] eRows ++ [sep, sep]
  have countA : countDividers aBody = 8 * q + 1 := by
    have aGap : countDividers [sep, sep] = 2 := rfl
    rw [lena, aGap] at aCount
    simp only [aBody, countDividers, List.countP_append]
    change countDividers (List.intercalate [sep, sep] aRows) + 3 = 8 * q + 1
    omega
  have countE : countDividers eBody = 8 * ((h - 1) * q) + 1 := by
    have eGap : countDividers [sep] = 1 := rfl
    rw [lene, eGap] at eCount
    simp only [eBody, countDividers, List.countP_append]
    change countDividers (List.intercalate [sep] eRows) + 2 = 8 * ((h - 1) * q) + 1
    omega
  have middle : eRows.isEmpty = false := List.isEmpty_eq_false_iff.mpr eNE
  have layout : (load p).tape.left =
      (([.blank, g, b, sep, sep] ++ aBody ++ eBody ++ aBody) ++
        List.replicate (2 * p.spacerBlocks) g).reverse := by
    change (([.blank, g, b, sep, sep] ++ aBody ++ (if eRows.isEmpty then [] else eBody) ++ aBody) ++
      List.replicate (2 * p.spacerBlocks) g).reverse = _
    simp only [middle, Bool.false_eq_true, if_false]
  rw [layout]
  have core : countDividers
      (([.blank, g, b, sep, sep] ++ aBody ++ eBody ++ aBody) ++
        List.replicate (2 * p.spacerBlocks) g).reverse =
      2 + countDividers aBody + countDividers eBody + countDividers aBody := by
    simp only [countDividers, List.countP_reverse, List.countP_append, List.countP_replicate]
    change 2 + countDividers aBody + countDividers eBody + countDividers aBody + 0 = _
    exact Nat.add_zero _
  rw [core, countA, countE]
  have expand : h + 1 = (h - 1) + 2 := by omega
  rw [expand]
  ring

private def soundEdge (symbols : List Complexity.Symbol) : Prop :=
  ∀ a ∈ symbols, a = b ∨ a = sep

private def atPrintRight (left right : List Complexity.Symbol)
    (separator : Bool := false) : Configuration :=
  ⟨if separator then 3 else 1, ⟨left, right⟩⟩

private def scanRightLeft (left : List Complexity.Symbol) :
    List Complexity.Symbol → List Complexity.Symbol
  | [] => left
  | .bit false :: rest => scanRightLeft (g :: left) rest
  | .sep :: rest => scanRightLeft (.blank :: left) rest
  | _ :: rest => scanRightLeft left rest

private theorem print_right_prefix_to
    (symbols left ending : List Complexity.Symbol) (separator : Bool)
    (valid : soundEdge symbols) :
    afterMoves symbols.length (atPrintRight left (symbols ++ ending) separator) =
      some (atPrintRight (scanRightLeft left symbols) ending separator) := by
  induction symbols generalizing left with
  | nil => rfl
  | cons a rest ih =>
    have head := valid a List.mem_cons_self
    have tail : soundEdge rest := fun x hx => valid x (List.mem_cons_of_mem a hx)
    rcases head with rfl | rfl
    · have op :
          Complexity.step biTagReference (atPrintRight left ((b :: rest) ++ ending) separator) =
            .inr (atPrintRight (g :: left) (rest ++ ending) separator) := by
        cases separator <;> rfl
      rw [List.length_cons, afterMoves, op]
      exact ih (g :: left) tail
    · have op :
          Complexity.step biTagReference
              (atPrintRight left ((sep :: rest) ++ ending) separator) =
            .inr (atPrintRight (.blank :: left) (rest ++ ending) separator) := by
        cases separator <;> rfl
      rw [List.length_cons, afterMoves, op]
      exact ih (.blank :: left) tail

/-- The two writes agree with an implicit or a single explicit boundary blank. -/
private theorem right_writes_end (symbols left ending : List Complexity.Symbol)
    (valid : soundEdge symbols) (boundary : ending = [] ∨ ending = [.blank]) :
    afterMoves (symbols.length + 2) (atPrintRight left (symbols ++ ending)) =
      some ⟨2, ⟨scanRightLeft left symbols, [g, b]⟩⟩ := by
  have scan := print_right_prefix_to symbols left ending false valid
  have writes : afterMoves 2 (atPrintRight (scanRightLeft left symbols) ending) =
      some ⟨2, ⟨scanRightLeft left symbols, [g, b]⟩⟩ := by
    rcases boundary with rfl | rfl <;> rfl
  exact afterMoves_add scan writes

/-- The initial rightward printing scan recognizes the blank at the far
end of a correctly framed suffix. It writes the first two new cells
and returns to the newly written green one in state u3. -/
theorem right_scan_writes_two (symbols left : List Complexity.Symbol)
    (valid : soundEdge symbols) :
    afterMoves (symbols.length + 2) (atPrintRight left (symbols ++ [.blank])) =
      some ⟨2, ⟨scanRightLeft left symbols, [g, b]⟩⟩ := by
  exact right_writes_end symbols left [.blank] valid (Or.inr rfl)

/-- A separator marker makes the fourth state append a separator and a zero.
The return leaves the head on the last cell of the marked suffix. -/
theorem right_scan_writes_separator (symbols left : List Complexity.Symbol)
    (valid : soundEdge symbols) :
    afterMoves (symbols.length + 3) (atPrintRight left (symbols ++ [.blank]) true) =
      some (match scanRightLeft left symbols with
        | [] => ⟨2, ⟨[], [.blank, sep, b]⟩⟩
        | found :: earlier => ⟨2, ⟨earlier, [found, sep, b]⟩⟩) := by
  have scan := print_right_prefix_to symbols left [.blank] true valid
  have writes (marked : List Complexity.Symbol) :
      afterMoves 3 (atPrintRight marked [.blank] true) =
        some (match marked with
          | [] => ⟨2, ⟨[], [.blank, sep, b]⟩⟩
          | found :: earlier => ⟨2, ⟨earlier, [found, sep, b]⟩⟩) := by
    cases marked <;> rfl
  exact afterMoves_add scan (writes _)

/-- The leftward scan uses the same four-instruction path at either a zero
or a separator when the preceding two cells are green. The third cell
selects the scanner that will append two zeros or a separator and a zero. -/
theorem print_marker_select (left right : List Complexity.Symbol)
    (marker : Complexity.Symbol) (valid : marker = b ∨ marker = sep) (separator : Bool) :
    afterMoves 4 ⟨2, ⟨g :: g :: (if separator then b else g) :: left, marker :: right⟩⟩ =
      some (atPrintRight ((if separator then g else b) :: left)
        (b :: b :: marker :: right) separator) := by
  rcases valid with rfl | rfl <;> cases separator <;> rfl

private def markedRightLetter : Complexity.Symbol → Complexity.Symbol
  | .bit false => g
  | .sep => .blank
  | other => other

private theorem scanRightLeft_eq (symbols left : List Complexity.Symbol)
    (valid : soundEdge symbols) :
    scanRightLeft left symbols = symbols.reverse.map markedRightLetter ++ left := by
  induction symbols generalizing left with
  | nil => rfl
  | cons a rest ih =>
    have head := valid a List.mem_cons_self
    have tail : soundEdge rest := fun x hx => valid x (List.mem_cons_of_mem a hx)
    rcases head with rfl | rfl
    · change scanRightLeft (g :: left) rest =
        ((b :: rest).reverse.map markedRightLetter) ++ left
      rw [ih _ tail]
      simp [List.reverse_cons, List.map_append, List.append_assoc, markedRightLetter, b]
    · change scanRightLeft (.blank :: left) rest =
        ((sep :: rest).reverse.map markedRightLetter) ++ left
      rw [ih _ tail]
      simp [List.reverse_cons, List.map_append, List.append_assoc, markedRightLetter, sep]

private theorem markedRightLetter_scannable (symbols : List Complexity.Symbol)
    (valid : soundEdge symbols) :
    ∀ a ∈ symbols.reverse.map markedRightLetter, a = g ∨ a = .blank := by
  intro a ha
  obtain ⟨original, hm, rfl⟩ := List.mem_map.mp ha
  rcases valid original (List.mem_reverse.mp hm) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem restore_markedRightLetter (symbols : List Complexity.Symbol)
    (valid : soundEdge symbols) :
    symbols.map (fun a => printLeftLetter (markedRightLetter a)) = symbols := by
  induction symbols with
  | nil => rfl
  | cons a rest ih =>
    have head := valid a List.mem_cons_self
    have tail : soundEdge rest := fun x hx => valid x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, ih tail]
    rcases head with rfl | rfl <;> rfl

private theorem recover_right_marks (symbols : List Complexity.Symbol)
    (valid : soundEdge symbols) :
    (symbols.reverse.map markedRightLetter).reverse.map printLeftLetter = symbols := by
  have reverseMarked :
      (symbols.reverse.map markedRightLetter).reverse = symbols.map markedRightLetter := by
    rw [← List.map_reverse, List.reverse_reverse]
  rw [reverseMarked, List.map_map]
  exact restore_markedRightLetter symbols valid

/-- One complete return through a three-green marker appends two bits to
the data and restores the old data symbols under the same left scan. -/
theorem print_zero_pair_cycle (data left : List Complexity.Symbol)
    (marker : Complexity.Symbol) (hm : marker = b ∨ marker = sep)
    (valid : soundEdge data) :
    afterMoves (4 + ((b :: b :: marker :: data).length + 2) + 1 +
      (b :: b :: marker :: data).length)
        ⟨2, ⟨g :: g :: g :: left, marker :: (data ++ [.blank])⟩⟩ =
      some ⟨2, ⟨left, b :: b :: b :: marker :: (data ++ [b, b])⟩⟩ := by
  let region := b :: b :: marker :: data
  have clean : soundEdge region := by
    intro a ha
    simp only [region, List.mem_cons] at ha
    rcases ha with rfl | rfl | rfl | ha
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hm
    · exact valid a ha
  let marked := region.reverse.map markedRightLetter
  have enter := print_marker_select left (data ++ [.blank]) marker hm false
  have scan := right_scan_writes_two region (b :: left) clean
  rw [scanRightLeft_eq region _ clean] at scan
  have turn (xs : List Complexity.Symbol) :
      afterMoves 1 ⟨2, ⟨xs ++ b :: left, [g, b]⟩⟩ =
        some (printLeftStart xs left b [b, b]) := by
    cases xs <;> rfl
  have restore := print_left_prefix marked left b [b, b] (markedRightLetter_scannable region clean)
  have path := afterMoves_add (afterMoves_add (afterMoves_add enter scan) (turn marked)) restore
  have recover : marked.reverse.map printLeftLetter = region := recover_right_marks region clean
  have length : marked.length = region.length := by simp [marked]
  rw [recover, length] at path
  simpa only [region, List.cons_append, ite_eq_right (by decide : ¬ false = true)] using path

/-- The separator branch costs one additional right-edge transition and
one fewer transition to start the leftward return. It restores the same
data region, with a separator and a zero appended. -/
theorem print_separator_cycle (data left : List Complexity.Symbol)
    (marker : Complexity.Symbol) (hm : marker = b ∨ marker = sep)
    (valid : soundEdge data) :
    afterMoves (4 + ((b :: b :: marker :: data).length + 3) +
      (b :: b :: marker :: data).length)
        ⟨2, ⟨g :: g :: b :: left, marker :: (data ++ [.blank])⟩⟩ =
      some ⟨2, ⟨left, g :: b :: b :: marker :: (data ++ [sep, b])⟩⟩ := by
  let region := b :: b :: marker :: data
  have clean : soundEdge region := by
    intro a ha
    simp only [region, List.mem_cons] at ha
    rcases ha with rfl | rfl | rfl | ha
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hm
    · exact valid a ha
  let marked := region.reverse.map markedRightLetter
  have enter := print_marker_select left (data ++ [.blank]) marker hm true
  have scan := right_scan_writes_separator region (g :: left) clean
  rw [scanRightLeft_eq region _ clean] at scan
  have turn (xs : List Complexity.Symbol) :
      (match xs ++ g :: left with
      | [] => (⟨2, ⟨[], [.blank, sep, b]⟩⟩ : Configuration)
      | a :: rest => ⟨2, ⟨rest, [a, sep, b]⟩⟩) =
        printLeftStart xs left g [sep, b] := by
    cases xs <;> rfl
  rw [turn] at scan
  have restore := print_left_prefix marked left g [sep, b] (markedRightLetter_scannable region clean)
  have path := afterMoves_add (afterMoves_add enter scan) restore
  have recover : marked.reverse.map printLeftLetter = region := recover_right_marks region clean
  have length : marked.length = region.length := by simp [marked]
  rw [recover, length] at path
  simpa only [region, List.cons_append, if_true] using path

/-- A terminal printing pass traverses the suffix and then the marked
production cells. The halt keeps the complete restored region. -/
theorem terminal_print_through_marks (symbols marks left ending : List Complexity.Symbol)
    (valid : soundEdge symbols) (scannable : ∀ a ∈ marks, a = g ∨ a = .blank)
    (boundary : ending = [] ∨ ending = [.blank]) :
    Complexity.run biTagReference
      (symbols.length + 2 + 1 + ((symbols.length + marks.length) + 3))
      (atPrintRight (marks ++ b :: g :: .blank :: left) (symbols ++ ending)) =
    some (true, ⟨left, .blank :: b :: b :: (marks.reverse.map printLeftLetter ++
      (symbols ++ [b, b]))⟩) := by
  let marked := symbols.reverse.map markedRightLetter
  have scan := right_writes_end symbols (marks ++ b :: g :: .blank :: left) ending valid boundary
  rw [scanRightLeft_eq symbols _ valid] at scan
  have enter (region : List Complexity.Symbol) :
      afterMoves 1 ⟨2, ⟨region ++ b :: g :: .blank :: left, [g, b]⟩⟩ =
        some (printLeftStart region (g :: .blank :: left) b [b, b]) := by
    cases region <;> rfl
  have entry : afterMoves 1
      ⟨2, ⟨marked ++ (marks ++ b :: g :: .blank :: left), [g, b]⟩⟩ =
      some (printLeftStart (marked ++ marks) (g :: .blank :: left) b [b, b]) := by
    simpa only [List.append_assoc] using enter (marked ++ marks)
  rw [run_after_moves _ (afterMoves_add scan entry)]
  have scanned (a : Complexity.Symbol) (ha : a ∈ marked ++ marks) : a = g ∨ a = .blank := by
    rcases List.mem_append.mp ha with h | h
    · exact markedRightLetter_scannable symbols valid a h
    · exact scannable a h
  have finish := halt_after_print_prefix (marked ++ marks) left [b, b] scanned
  have recover : marked.reverse.map printLeftLetter = symbols := recover_right_marks symbols valid
  have length : marked.length = symbols.length := by simp [marked]
  simp only [List.length_append, length, List.reverse_append, List.map_append, recover,
    List.append_assoc] at finish
  exact finish

/-- The same terminal pass starts directly at the sentinel when there are
no intervening marked production cells. -/
theorem terminal_print_return (symbols left : List Complexity.Symbol)
    (valid : soundEdge symbols) :
    Complexity.run biTagReference (symbols.length + 2 + 1 + (symbols.length + 3))
        (atPrintRight (b :: g :: .blank :: left) (symbols ++ [.blank])) =
      some (true, ⟨left, .blank :: b :: b :: (symbols ++ [b, b])⟩) := by
  simpa only [List.length_nil, Nat.add_zero, List.nil_append, List.reverse_nil, List.map_nil]
    using terminal_print_through_marks symbols [] left [.blank] valid (fun _ h => nomatch h)
      (Or.inr rfl)

private def isGreen (xs : List Complexity.Symbol) : Prop := ∀ a ∈ xs, a = g

private def isIndexText (xs : List Complexity.Symbol) : Prop := ∀ a ∈ xs, a = g ∨ a = sep

private theorem dividers_decompose (xs left : List Complexity.Symbol) (valid : isIndexText xs) :
    ∃ used blocks, isGreen used ∧ (∀ block ∈ blocks, isGreen block) ∧
      xs ++ sep :: left = used ++ sep :: dividers left blocks := by
  induction xs with
  | nil => exact ⟨[], [], (fun _ h => nomatch h), (fun _ h => nomatch h), rfl⟩
  | cons a xs ih =>
    obtain ⟨used, blocks, head, rest, eq⟩ := ih (fun x h => valid x (List.mem_cons_of_mem a h))
    rcases valid a List.mem_cons_self with rfl | rfl
    · refine ⟨g :: used, blocks, ?_, rest, ?_⟩
      · intro x h
        rcases List.mem_cons.mp h with rfl | h
        · rfl
        · exact head x h
      · exact congrArg (g :: ·) eq
    · refine ⟨[], used :: blocks, (fun _ h => nomatch h), ?_, ?_⟩
      · intro block h
        rcases List.mem_cons.mp h with rfl | h
        · exact head
        · exact rest block h
      · exact congrArg (sep :: ·) eq

private theorem dividers_count_add (xs ys : List Complexity.Symbol) :
    countDividers (xs ++ ys) = countDividers xs + countDividers ys := by
  exact List.countP_append

private theorem green_count (word : List Complexity.Symbol) (all : isGreen word) :
    countDividers word = 0 := by
  apply List.countP_eq_zero.mpr
  intro a ha
  rw [all a ha]
  decide

private theorem dividers_count (blocks : List (List Complexity.Symbol)) (left : List Complexity.Symbol)
    (all : ∀ block ∈ blocks, isGreen block) :
    countDividers (dividers left blocks) = blocks.length + countDividers left := by
  induction blocks with
  | nil => simp [dividers]
  | cons block blocks ih =>
    have first := green_count block (all block List.mem_cons_self)
    have rest := ih (fun row h => all row (List.mem_cons_of_mem block h))
    have sepCount (tail : List Complexity.Symbol) : countDividers (sep :: tail) =
        countDividers tail + 1 := by
      exact List.countP_cons_of_pos rfl
    simp only [dividers, dividers_count_add, first, Nat.zero_add, sepCount, rest, List.length_cons]
    omega

private theorem covered_scannable (used : List Complexity.Symbol)
    (blocks : List (List Complexity.Symbol)) (scannable : ∀ a ∈ used, a = g ∨ a = .blank)
    (green : ∀ block ∈ blocks, isGreen block) : ∀ a ∈ covered used blocks, a = g ∨ a = .blank := by
  have extend (used block : List Complexity.Symbol)
      (allowed : ∀ a ∈ used, a = g ∨ a = .blank) (plain : isGreen block) :
      ∀ a ∈ extendUsed used block, a = g ∨ a = .blank := by
    intro a h
    simp only [extendUsed, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | rfl | h
    · exact Or.inl rfl
    · exact allowed a h
    · exact Or.inr rfl
    · exact Or.inl (plain a h)
  induction blocks generalizing used with
  | nil => exact extend used [] scannable (fun _ h => nomatch h)
  | cons block blocks ih =>
    exact ih (extendUsed used block) (extend used block scannable (green block List.mem_cons_self))
      (fun row h => green row (List.mem_cons_of_mem block h))

private theorem covered_layout (used : List Complexity.Symbol)
    (blocks : List (List Complexity.Symbol)) :
    covered used blocks = List.replicate (blocks.length + 1) g ++ used ++
      (blocks.flatMap (fun block => .blank :: block) ++ [.blank]) := by
  induction blocks generalizing used with
  | nil => simp [covered, extendUsed]
  | cons block blocks ih =>
    simp only [covered, ih, extendUsed, List.length_cons, List.flatMap_cons]
    rw [List.replicate_succ' (n := blocks.length + 1)]
    simp only [List.append_assoc, List.singleton_append, List.cons_append]

private theorem restored_marks (spacers : Nat) (blocks : List (List Complexity.Symbol)) :
    let marks := covered (List.replicate spacers g) ([] :: [] :: blocks)
    ∃ earlier, (.blank :: marks).reverse.map printLeftLetter =
      earlier ++ [sep, sep] ++ List.replicate (([] :: [] :: blocks).length + 1 + spacers) b ++ [sep] := by
  simp only
  rw [covered_layout]
  have recoverGreen (n : Nat) : ((List.replicate n g).reverse.map printLeftLetter) =
      List.replicate n b := by
    simp [printLeftLetter]
  refine ⟨((blocks.flatMap fun block => .blank :: block) ++ [.blank]).reverse.map printLeftLetter, ?_⟩
  simp only [List.flatMap_cons, List.singleton_append, List.cons_append, List.reverse_cons,
    List.reverse_append, List.map_append, List.map_cons, List.map_nil, printLeftLetter, recoverGreen]
  have frame (n : Nat) : List.replicate spacers b ++ (List.replicate n b ++ [sep]) =
      List.replicate (n + spacers) b ++ [sep] := by
    rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_comm spacers]
  simp only [List.append_assoc, List.cons_append, List.nil_append, frame]

private theorem halt_from_dividers (used : List Complexity.Symbol)
    (blocks : List (List Complexity.Symbol)) (symbols left : List Complexity.Symbol)
    (head : ∀ a ∈ used, a = g ∨ a = .blank) (rest : ∀ block ∈ blocks, isGreen block)
    (data : soundEdge symbols) :
    ∃ fuel, Complexity.run biTagReference fuel
      ⟨0, ⟨used ++ sep :: dividers (b :: g :: .blank :: left) blocks,
        List.replicate (blocks.length + 1) b ++ sep :: symbols⟩⟩ =
    some (true, ⟨left, .blank :: b :: b :: ((.blank :: covered used blocks).reverse.map
      printLeftLetter ++ (symbols ++ [b, b]))⟩) := by
  let sentinel := b :: g :: .blank :: left
  have scanned := covered_scannable used blocks head rest
  have indexed := index_production_prefix blocks used sentinel (sep :: symbols) head rest
  have sepStep : afterMoves 1
      ⟨0, ⟨covered used blocks ++ sentinel, sep :: symbols⟩⟩ =
      some (atPrintRight ((.blank :: covered used blocks) ++ sentinel) symbols) := rfl
  have qualified (a : Complexity.Symbol) (h : a ∈ .blank :: covered used blocks) :
      a = g ∨ a = .blank := by
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    · exact scanned a h
  let ticks := symbols.length + 2 + 1 + ((symbols.length + (.blank :: covered used blocks).length) + 3)
  have halt : Complexity.run biTagReference ticks
      (atPrintRight ((.blank :: covered used blocks) ++ sentinel) symbols) =
      some (true, ⟨left, .blank :: b :: b :: ((.blank :: covered used blocks).reverse.map printLeftLetter ++
        (symbols ++ [b, b]))⟩) := by
    simpa only [List.append_nil] using
      terminal_print_through_marks symbols (.blank :: covered used blocks) left [] data qualified
        (Or.inl rfl)
  exact ⟨indexTicks used blocks + 1 + ticks,
    (run_after_moves ticks (afterMoves_add indexed sepStep)).trans halt⟩

/-- Complete indexing and a real halt from a terminal zero run that spans
every divider. The suffix symbols survive in order on the complete halt tape. -/
theorem terminal_index_then_halt (text symbols left : List Complexity.Symbol)
    (valid : isIndexText text) (data : soundEdge symbols) :
    ∃ fuel marks, (∀ a ∈ marks, a = g ∨ a = .blank) ∧
      Complexity.run biTagReference fuel
        ⟨0, ⟨text ++ sep :: b :: g :: .blank :: left,
          List.replicate (countDividers text + 1) b ++ sep :: symbols⟩⟩ =
      some (true, ⟨left, .blank :: b :: b :: ((.blank :: marks).reverse.map printLeftLetter ++
        (symbols ++ [b, b]))⟩) := by
  let sentinel := b :: g :: .blank :: left
  obtain ⟨used, blocks, head, rest, layout⟩ := dividers_decompose text sentinel valid
  have consume : countDividers text = blocks.length := by
    have both := congrArg countDividers layout
    have sepCount (tail : List Complexity.Symbol) : countDividers (sep :: tail) =
        countDividers tail + 1 := List.countP_cons_of_pos rfl
    simp only [dividers_count_add, sepCount, green_count used head, Nat.zero_add,
      dividers_count blocks sentinel rest] at both
    omega
  have initial : ∀ a ∈ used, a = g ∨ a = .blank := fun a h => Or.inl (head a h)
  obtain ⟨ticks, halt⟩ := halt_from_dividers used blocks symbols left initial rest data
  refine ⟨ticks, covered used blocks, covered_scannable used blocks initial rest, ?_⟩
  rw [consume, show text ++ sep :: b :: g :: .blank :: left =
    used ++ sep :: dividers sentinel blocks from layout]
  exact halt

/-- Three consecutive dividers after the spacer give the two separators
immediately before the final marker. The positive marker length includes
every indexed divider and all spacer cells. -/
theorem terminal_frame_for_spacer (spacers : Nat) (blocks : List (List Complexity.Symbol))
    (symbols left : List Complexity.Symbol) (green : ∀ block ∈ blocks, isGreen block)
    (data : soundEdge symbols) :
    let count := ([] :: [] :: blocks).length + 1
    ∃ fuel earlier, Complexity.run biTagReference fuel
      ⟨0, ⟨List.replicate spacers g ++ sep :: sep :: sep :: dividers (b :: g :: .blank :: left) blocks,
        List.replicate count b ++ sep :: symbols⟩⟩ =
    some (true, ⟨left, .blank :: b :: b :: (earlier ++ [sep, sep] ++
      List.replicate (count + spacers) b ++ [sep] ++ symbols ++ [b, b])⟩) := by
  have padding (a : Complexity.Symbol) (h : a ∈ List.replicate spacers g) : a = g ∨ a = .blank :=
    Or.inl (List.eq_of_mem_replicate h)
  have rows (block : List Complexity.Symbol) (h : block ∈ [] :: [] :: blocks) : isGreen block := by
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact fun _ h => nomatch h
    · exact fun _ h => nomatch h
    · exact green block h
  obtain ⟨ticks, stop⟩ := halt_from_dividers (List.replicate spacers g) ([] :: [] :: blocks)
    symbols left padding rows data
  obtain ⟨earlier, shape⟩ := restored_marks spacers blocks
  rw [shape] at stop
  exact ⟨ticks, earlier, by simpa only [dividers, List.nil_append, List.append_assoc] using stop⟩

private theorem isIndexText_append (xs ys : List Complexity.Symbol)
    (hx : isIndexText xs) (hy : isIndexText ys) : isIndexText (xs ++ ys) := by
  intro a member
  rcases List.mem_append.mp member with h | h
  · exact hx a h
  · exact hy a h

private theorem isIndexText_replicate_g (n : Nat) : isIndexText (List.replicate n g) :=
  fun _ h => Or.inl (List.eq_of_mem_replicate h)

private theorem isIndexText_sep (n : Nat) : isIndexText (List.replicate n sep) :=
  fun _ h => Or.inr (List.eq_of_mem_replicate h)

private theorem isIndexText_intercalate (gap : List Complexity.Symbol)
    (rows : List (List Complexity.Symbol)) (allowed : isIndexText gap)
    (each : ∀ row ∈ rows, isIndexText row) : isIndexText (gap.intercalate rows) := by
  induction rows with
  | nil => exact fun _ h => nomatch h
  | cons row rest ih =>
    have head := each row List.mem_cons_self
    cases rest with
    | nil => simpa only [List.intercalate_singleton] using head
    | cons second rest =>
      rw [List.intercalate_cons_cons]
      exact isIndexText_append _ _ (isIndexText_append row gap head allowed)
        (ih (fun xs member => each xs (List.mem_cons_of_mem row member)))

private theorem letter_rule_indexable {q : Nat} (a : Fin q) : isIndexText (aRule a) := by
  unfold aRule
  exact isIndexText_append _ _
    (isIndexText_append _ _ (isIndexText_sep 5) (isIndexText_replicate_g _))
    (isIndexText_sep 1)

private theorem production_rule_indexable {q h : Nat} (p : Production q h) :
    isIndexText (actionRule p) := by
  cases p with
  | one a tag =>
    exact isIndexText_append _ _
      (isIndexText_append _ _ (isIndexText_append _ _
        (isIndexText_append _ _ (isIndexText_sep 4) (isIndexText_replicate_g _))
        (isIndexText_sep 2)) (isIndexText_replicate_g _)) (isIndexText_sep 1)
  | two a b tag =>
    exact isIndexText_append _ _ (isIndexText_append _ _ (isIndexText_append _ _
      (isIndexText_append _ _ (isIndexText_append _ _
        (isIndexText_append _ _ (isIndexText_sep 2) (isIndexText_replicate_g _))
        (isIndexText_sep 2)) (isIndexText_replicate_g _))
      (isIndexText_sep 2)) (isIndexText_replicate_g _)) (isIndexText_sep 1)

private theorem load_left_text {q h : Nat} (p : Input q h) :
    ∃ text, isIndexText text ∧ (load p).tape.left = List.replicate (2 * p.spacerBlocks) g ++
      (sep :: sep :: sep :: (text ++ sep :: b :: g :: [.blank])) := by
  let as := (List.finRange q).reverse
  let aRows := as.map aRule
  let eRows := (List.finRange (h - 1)).reverse.flatMap fun tag =>
    as.map fun a => actionRule (p.productions tag a)
  let aBody := List.intercalate [sep, sep] aRows ++ [sep, sep, sep]
  let eBody := if eRows.isEmpty then [] else List.intercalate [sep] eRows ++ [sep, sep]
  have indexedA : isIndexText aBody := by
    apply isIndexText_append _ _ _ (isIndexText_sep 3)
    apply isIndexText_intercalate _ _ (isIndexText_sep 2)
    intro row member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
    exact letter_rule_indexable a
  have indexedE : isIndexText eBody := by
    dsimp only [eBody]
    split
    · exact fun _ hx => nomatch hx
    · apply isIndexText_append _ _ _ (isIndexText_sep 2)
      apply isIndexText_intercalate _ _ (isIndexText_sep 1)
      intro row member
      obtain ⟨tag, _, rows⟩ := List.mem_flatMap.mp member
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp rows
      exact production_rule_indexable (p.productions tag a)
  let aRowsBody := List.intercalate [sep, sep] aRows
  let interior := [sep] ++ aBody ++ eBody ++ aRowsBody
  have indexed := isIndexText_append _ _ (isIndexText_append _ _
    (isIndexText_append _ _ (isIndexText_sep 1) indexedA) indexedE) (by
    apply isIndexText_intercalate _ _ (isIndexText_sep 2)
    intro row member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
    exact letter_rule_indexable a)
  refine ⟨interior.reverse, fun a member => indexed a (List.mem_reverse.mp member), ?_⟩
  change (([.blank, g, b, sep, sep] ++ aBody ++ eBody ++ aBody) ++
    List.replicate (2 * p.spacerBlocks) g).reverse = _
  have lastDividers : [Complexity.Symbol.blank, g, b, sep, sep] ++ aBody ++ eBody ++ aBody =
      ([.blank, g, b, sep] ++ interior) ++ [sep, sep, sep] := by
    simp only [aBody, interior, aRowsBody, List.append_assoc] <;> rfl
  rw [lastDividers]
  simp only [List.reverse_append, List.reverse_replicate, List.append_assoc] <;> rfl

private theorem raw_data_edge {q : Nat} (letters : List (Fin q)) :
    soundEdge (letters.flatMap aData ++ [b]) := by
  have plain (a : Fin q) : soundEdge (aData a) := by
    intro s member
    rcases List.mem_append.mp member with bits | stop
    · exact Or.inl (List.eq_of_mem_replicate bits)
    · exact Or.inr (List.mem_singleton.mp stop)
  intro s member
  rcases List.mem_append.mp member with inputs | finish
  · obtain ⟨a, _, occurs⟩ := List.mem_flatMap.mp inputs
    exact plain a s occurs
  · exact Or.inl (List.mem_singleton.mp finish)

/-- For the admitted loader domain, a terminal E at the head gives a real
halt of the fixed six-state program. The original suffix and the final two
written zeros survive on the right. -/
theorem loaded_terminal_halts {q h : Nat} (p : Input q h) (letters : 0 < q)
    (tags : 2 ≤ h) (atHead : p.beforeTag = []) (terminal : p.tag.val + 1 = h) :
    ∃ fuel earlier, Complexity.run biTagReference fuel (load p) =
      some (true, ⟨[], .blank :: b :: b :: (earlier ++ [sep, sep] ++
        List.replicate (8 * q * (h + 1) + 5 + 2 * p.spacerBlocks) b ++ [sep] ++
        p.afterTag.flatMap aData ++ [b, b, b])⟩) := by
  obtain ⟨text, indexable, l⟩ := load_left_text p
  obtain ⟨first, blocks, top, behind, split⟩ := dividers_decompose text [b, g, .blank] indexable
  let rows := first :: blocks
  have leftEq : (load p).tape.left = List.replicate (2 * p.spacerBlocks) g ++
      sep :: sep :: sep :: dividers [b, g, .blank] rows := by
    rw [l]
    change List.replicate (2 * p.spacerBlocks) g ++
        sep :: sep :: sep :: (text ++ sep :: [b, g, .blank]) = _
    rw [split] <;> rfl
  have greens (block : List Complexity.Symbol) (h : block ∈ rows) : isGreen block := by
    rcases List.mem_cons.mp h with rfl | member
    · exact top
    · exact behind block member
  have textCount : ([] :: [] :: rows).length + 1 = 8 * q * (h + 1) + 5 := by
    have count := load_terminal_divider_count p letters tags
    have prep : countDividers (List.replicate (2 * p.spacerBlocks) g) = 0 :=
      green_count _ (fun _ h => List.eq_of_mem_replicate h)
    have sepCount (tail : List Complexity.Symbol) : countDividers (sep :: tail) =
        countDividers tail + 1 := List.countP_cons_of_pos rfl
    rw [leftEq] at count
    simp only [dividers_count_add, prep, Nat.zero_add, sepCount,
      dividers_count rows [b, g, .blank] greens, List.length_cons] at count
    change rows.length + 0 + 1 + 1 + 1 = _ at count
    simp only [List.length_cons]
    omega
  have start : load p = ⟨0, ⟨List.replicate (2 * p.spacerBlocks) g ++
      sep :: sep :: sep :: dividers [b, g, .blank] rows,
      List.replicate (8 * q * (h + 1) + 5) b ++ sep :: (p.afterTag.flatMap aData ++ [b])⟩⟩ := by
    have r : (load p).tape.right =
        List.replicate (8 * q * (h + 1) + 5) b ++ sep :: (p.afterTag.flatMap aData ++ [b]) := by
      simp [load, dataTape, eData, terminal, atHead, List.append_assoc]
    change (⟨0, ⟨(load p).tape.left, (load p).tape.right⟩⟩ : Configuration) = _
    rw [leftEq, r]
  obtain ⟨fuel, earlier, halt⟩ := terminal_frame_for_spacer (2 * p.spacerBlocks) rows
    (p.afterTag.flatMap aData ++ [b]) [] greens (raw_data_edge p.afterTag)
  refine ⟨fuel, earlier, ?_⟩
  rw [start]
  simpa only [textCount, List.append_assoc, List.singleton_append] using halt

/-- The special second-letter length has residue five, but it is
strictly below the genuine terminal marker even for the largest letter. -/
theorem special_letter_lt_terminal {q h : Nat} (a : Fin q) :
    8 * h * q + 8 * a.val + 5 < 8 * q * (h + 1) + 5 := by
  have hlt := a.isLt
  have hmul : 8 * h * q = 8 * q * h := by
    simp only [Nat.mul_assoc, Nat.mul_comm h q]
  have expand : 8 * q * (h + 1) = 8 * q * h + 8 * q := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [hmul, expand]
  omega

end D5.S0.Computability.WordNetwork.BiTagPhases
