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

private theorem synchronized_nonempty {q h : Nat} (p : Input q h) (c : Configuration)
    (sync : Synchronized p c) (present : p.beforeTag ≠ []) :
    ∃ a extended rest spacers, p.beforeTag = a :: rest.map Prod.fst ∧
      ConfigEquivalent c (synchronizedConfig p ((a, extended) :: rest) spacers) := by
  obtain ⟨encoded, spacers, decodePrefix, shape⟩ := sync
  cases encoded with
  | nil => exact (present decodePrefix.symm).elim
  | cons item rest =>
    exact ⟨item.1, item.2, rest, spacers, decodePrefix.symm, by simpa using shape⟩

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
  have lettersCount : as.length = q := by simp only [as, List.length_reverse, List.length_finRange]
  have lena : aRows.length = q := by simp only [aRows, List.length_map, lettersCount]
  have lene : eRows.length = (h - 1) * q := by
    have rows (entries : List (Fin (h - 1))) :
        (entries.flatMap fun tag => as.map fun a => actionRule (p.productions tag a)).length =
          entries.length * q := by
      induction entries with
      | nil => simp
      | cons entry rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, lettersCount, ih,
          List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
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
private theorem right_writes_separator (symbols left ending : List Complexity.Symbol)
    (valid : soundEdge symbols) (boundary : ending = [] ∨ ending = [.blank]) :
    afterMoves (symbols.length + 3) (atPrintRight left (symbols ++ ending) true) =
      some (match scanRightLeft left symbols with
        | [] => ⟨2, ⟨[], [.blank, sep, b]⟩⟩
        | found :: earlier => ⟨2, ⟨earlier, [found, sep, b]⟩⟩) := by
  have scan := print_right_prefix_to symbols left ending true valid
  have writes (marked : List Complexity.Symbol) :
      afterMoves 3 (atPrintRight marked ending true) =
        some (match marked with
          | [] => ⟨2, ⟨[], [.blank, sep, b]⟩⟩
          | found :: earlier => ⟨2, ⟨earlier, [found, sep, b]⟩⟩) := by
    rcases boundary with rfl | rfl <;> cases marked <;> rfl
  exact afterMoves_add scan (writes _)

/-- Append a separator and a zero at a blank right edge. -/
theorem right_scan_writes_separator (symbols left : List Complexity.Symbol)
    (valid : soundEdge symbols) :
    afterMoves (symbols.length + 3) (atPrintRight left (symbols ++ [.blank]) true) =
      some (match scanRightLeft left symbols with
        | [] => ⟨2, ⟨[], [.blank, sep, b]⟩⟩
        | found :: earlier => ⟨2, ⟨earlier, [found, sep, b]⟩⟩) :=
  right_writes_separator symbols left [.blank] valid (Or.inr rfl)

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
private theorem print_zero_pair_cycle_at (data left ending : List Complexity.Symbol)
    (marker : Complexity.Symbol) (hm : marker = b ∨ marker = sep)
    (valid : soundEdge data) (boundary : ending = [] ∨ ending = [.blank]) :
    afterMoves (4 + ((b :: b :: marker :: data).length + 2) + 1 +
      (b :: b :: marker :: data).length)
        ⟨2, ⟨g :: g :: g :: left, marker :: (data ++ ending)⟩⟩ =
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
  have enter := print_marker_select left (data ++ ending) marker hm false
  have scan := right_writes_end region (b :: left) ending clean boundary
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

/-- Append two zeros at a blank right edge and return to the left marker. -/
theorem print_zero_pair_cycle (data left : List Complexity.Symbol)
    (marker : Complexity.Symbol) (hm : marker = b ∨ marker = sep)
    (valid : soundEdge data) :
    afterMoves (4 + ((b :: b :: marker :: data).length + 2) + 1 +
      (b :: b :: marker :: data).length)
        ⟨2, ⟨g :: g :: g :: left, marker :: (data ++ [.blank])⟩⟩ =
      some ⟨2, ⟨left, b :: b :: b :: marker :: (data ++ [b, b])⟩⟩ :=
  print_zero_pair_cycle_at data left [.blank] marker hm valid (Or.inr rfl)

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

private theorem soundEdge_append (a z : List Complexity.Symbol)
    (ha : soundEdge a) (hz : soundEdge z) : soundEdge (a ++ z) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hz x h

private theorem soundEdge_cons (a : Complexity.Symbol) (tail : List Complexity.Symbol)
    (h : a = b ∨ a = sep) (valid : soundEdge tail) : soundEdge (a :: tail) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact valid x hx

private theorem soundEdge_zeros (n : Nat) : soundEdge (List.replicate n b) :=
  fun _ h => Or.inl (List.eq_of_mem_replicate h)

/-- A production row contains a literal separator beyond its last two
green cells. State u6 reads the second green cell and switches to the
separator scanner, which starts on that literal separator. -/
private theorem literal_separator_cycle (region left : List Complexity.Symbol)
    (next : Complexity.Symbol) (valid : soundEdge region) (nonempty : region ≠ []) :
    ∃ fuel, afterMoves fuel ⟨2, ⟨g :: g :: sep :: next :: left, region⟩⟩ =
      some ⟨2, ⟨left, next :: sep :: b :: b :: (region ++ [sep, b])⟩⟩ := by
  let printed := sep :: b :: b :: region
  have clean : soundEdge printed := soundEdge_cons _ _ (Or.inr rfl)
    (soundEdge_cons _ _ (Or.inl rfl) (soundEdge_cons _ _ (Or.inl rfl) valid))
  have start : afterMoves 3 ⟨2, ⟨g :: g :: sep :: next :: left, region⟩⟩ =
      some (atPrintRight (next :: left) printed true) := by
    cases region with
    | nil => exact False.elim (nonempty rfl)
    | cons a tail =>
      rcases valid a List.mem_cons_self with rfl | rfl <;> rfl
  have scan := right_writes_separator printed (next :: left) [] clean (Or.inl rfl)
  rw [List.append_nil, scanRightLeft_eq printed _ clean] at scan
  let marked := printed.reverse.map markedRightLetter
  have turn (xs : List Complexity.Symbol) :
      (match xs ++ next :: left with
        | [] => (⟨2, ⟨[], [.blank, sep, b]⟩⟩ : Configuration)
        | a :: rest => ⟨2, ⟨rest, [a, sep, b]⟩⟩) =
      printLeftStart xs left next [sep, b] := by
    cases xs <;> rfl
  rw [turn marked] at scan
  have back := print_left_prefix marked left next [sep, b]
    (markedRightLetter_scannable printed clean)
  have recover : marked.reverse.map printLeftLetter = printed := recover_right_marks printed clean
  rw [recover] at back
  exact ⟨3 + (printed.length + 3) + marked.length,
    afterMoves_add (afterMoves_add start scan) back⟩

private theorem print_zero_pairs (n : Nat) (data left : List Complexity.Symbol)
    (marker : Complexity.Symbol) (hm : marker = b ∨ marker = sep) (valid : soundEdge data) :
    ∃ fuel, afterMoves fuel
        ⟨2, ⟨List.replicate (3 * n) g ++ left, marker :: data⟩⟩ =
      some ⟨2, ⟨left, List.replicate (3 * n) b ++
        marker :: (data ++ List.replicate (2 * n) b)⟩⟩ := by
  induction n generalizing data left marker with
  | zero => exact ⟨0, by simp [afterMoves]⟩
  | succ n ih =>
    let tail := b :: b :: marker :: (data ++ [b, b])
    have newData : soundEdge tail := soundEdge_cons _ _ (Or.inl rfl)
      (soundEdge_cons _ _ (Or.inl rfl) (soundEdge_cons _ _ hm
        (soundEdge_append _ _ valid (soundEdge_zeros 2))))
    have first := print_zero_pair_cycle_at data (List.replicate (3 * n) g ++ left)
      [] marker hm valid (Or.inl rfl)
    rw [List.append_nil] at first
    obtain ⟨more, rest⟩ := ih tail left b (Or.inl rfl) newData
    have full := afterMoves_add first rest
    have leftShape : List.replicate (3 * (n + 1)) g ++ left =
        g :: g :: g :: (List.replicate (3 * n) g ++ left) := by
      rw [show 3 * (n + 1) = 3 + 3 * n by omega,
        ← List.replicate_append_replicate, List.append_assoc] <;> rfl
    have restore : List.replicate (3 * n) b ++ b :: (tail ++ List.replicate (2 * n) b) =
        List.replicate (3 * (n + 1)) b ++ marker :: (data ++ List.replicate (2 * (n + 1)) b) := by
      have frontRun : List.replicate (3 * (n + 1)) b =
          List.replicate (3 * n) b ++ [b, b, b] := by
        change List.replicate (3 * (n + 1)) b =
          List.replicate (3 * n) b ++ List.replicate 3 b
        rw [List.replicate_append_replicate, show 3 * (n + 1) = 3 * n + 3 by omega]
      have suffix : List.replicate (2 * (n + 1)) b =
          [b, b] ++ List.replicate (2 * n) b := by
        change List.replicate (2 * (n + 1)) b =
          List.replicate 2 b ++ List.replicate (2 * n) b
        rw [List.replicate_append_replicate, show 2 * (n + 1) = 2 + 2 * n by omega]
      simp only [frontRun, suffix, tail, List.cons_append, List.nil_append, List.append_assoc]
    exact ⟨4 + ((b :: b :: marker :: data).length + 2) + 1 +
      (b :: b :: marker :: data).length + more, by
        simpa only [leftShape, ← restore] using full⟩

private theorem print_separated_run (n : Nat) (data left : List Complexity.Symbol)
    (valid : soundEdge data) :
    ∃ fuel, afterMoves fuel
        ⟨2, ⟨List.replicate (3 * n + 2) g ++ sep :: sep :: left, sep :: data⟩⟩ =
      some ⟨2, ⟨left, sep :: sep :: b :: b :: (List.replicate (3 * n) b ++
        sep :: (data ++ List.replicate (2 * n) b ++ [sep, b]))⟩⟩ := by
  have leftShape : List.replicate (3 * n + 2) g ++ sep :: sep :: left =
      List.replicate (3 * n) g ++ g :: g :: sep :: sep :: left := by
    rw [← List.replicate_append_replicate, List.append_assoc] <;> rfl
  obtain ⟨ticks, pairs⟩ := print_zero_pairs n data (g :: g :: sep :: sep :: left)
    sep (Or.inr rfl) valid
  let middle := List.replicate (3 * n) b ++ sep :: (data ++ List.replicate (2 * n) b)
  have framed : soundEdge middle := soundEdge_append _ _ (soundEdge_zeros _)
    (soundEdge_cons _ _ (Or.inr rfl) (soundEdge_append _ _ valid (soundEdge_zeros _)))
  have nonempty : middle ≠ [] := by simp [middle]
  obtain ⟨final, printed⟩ := literal_separator_cycle middle left sep framed nonempty
  refine ⟨ticks + final, ?_⟩
  rw [leftShape]
  have path := afterMoves_add pairs printed
  simpa only [middle, List.append_assoc, List.cons_append] using path

/-- The selected ordinary-letter row yields its exact new letter block.
The head stops at the preceding green-run separator, before restoration
of the production text and the old data delimiter. -/
theorem print_letter_row {q : Nat} (a : Fin q) (data left : List Complexity.Symbol)
    (valid : soundEdge data) :
    ∃ fuel, afterMoves fuel
        ⟨2, ⟨List.replicate (12 * a.val + 2) g ++ sep :: sep :: left, sep :: data⟩⟩ =
      some ⟨2, ⟨left, sep :: sep :: b :: b :: (List.replicate (12 * a.val) b ++
        sep :: (data ++ List.replicate (8 * a.val) b ++ [sep, b]))⟩⟩ := by
  simpa only [
    show 3 * (4 * a.val) = 12 * a.val by omega,
    show 2 * (4 * a.val) = 8 * a.val by omega] using print_separated_run (4 * a.val) data left valid

private def fieldInput (n : Nat) (left : List Complexity.Symbol) : List Complexity.Symbol :=
  List.replicate (3 * n + 2) g ++ sep :: sep :: left

private def fieldOutput (n : Nat) (data : List Complexity.Symbol) : List Complexity.Symbol :=
  sep :: b :: b :: (List.replicate (3 * n) b ++ sep :: (data ++ List.replicate (2 * n) b ++ [sep, b]))

private theorem fieldOutput_valid (n : Nat) (data : List Complexity.Symbol) (valid : soundEdge data) :
    soundEdge (fieldOutput n data) := by
  have suffix : soundEdge (data ++ List.replicate (2 * n) b ++ [sep, b]) :=
    soundEdge_append _ _ (soundEdge_append _ _ valid (soundEdge_zeros _))
      (soundEdge_cons _ _ (Or.inr rfl) (soundEdge_zeros 1))
  exact soundEdge_cons _ _ (Or.inr rfl) (soundEdge_cons _ _ (Or.inl rfl)
    (soundEdge_cons _ _ (Or.inl rfl) (soundEdge_append _ _ (soundEdge_zeros _)
      (soundEdge_cons _ _ (Or.inr rfl) suffix))))

/-- Each separated field of a production is consumed by the actual
printing transitions. The returned tape includes the marks needed to
restore the production text. -/
theorem print_separated_fields (fields : List Nat) (data left : List Complexity.Symbol)
    (valid : soundEdge data) :
    ∃ fuel, afterMoves fuel
        ⟨2, ⟨fields.foldr fieldInput left, sep :: data⟩⟩ =
      some ⟨2, ⟨left, sep :: fields.foldl (fun accumulated n => fieldOutput n accumulated) data⟩⟩ := by
  induction fields generalizing data with
  | nil => exact ⟨0, rfl⟩
  | cons n fields ih =>
    obtain ⟨first, printed⟩ := print_separated_run n data (fields.foldr fieldInput left) valid
    obtain ⟨rest, next⟩ := ih (fieldOutput n data) (fieldOutput_valid n data valid)
    exact ⟨first + rest, afterMoves_add printed next⟩

private theorem finish_tag_print (k : Nat) (data left : List Complexity.Symbol)
    (valid : soundEdge data) :
    ∃ fuel, afterMoves fuel ⟨2, ⟨List.replicate (3 * k) g ++ sep :: left, sep :: data⟩⟩ =
      some ⟨4, ⟨left, sep :: (List.replicate (3 * k) b ++ sep :: (data ++ List.replicate (2 * k) b))⟩⟩ := by
  obtain ⟨fuel, printed⟩ := print_zero_pairs k data (sep :: left) sep (Or.inr rfl) valid
  have turn : afterMoves 1
      ⟨2, ⟨sep :: left, List.replicate (3 * k) b ++ sep :: (data ++ List.replicate (2 * k) b)⟩⟩ =
      some ⟨4, ⟨left, sep :: (List.replicate (3 * k) b ++ sep :: (data ++ List.replicate (2 * k) b))⟩⟩ := by
    cases k <;> rfl
  exact ⟨fuel + 1, afterMoves_add printed turn⟩

/-- Printing one or two letter fields and a nonterminal tag reaches
the restoration state with the original suffix and the appended fields. -/
theorem print_nonterminal_fields (fields : List Nat) (tagTriples : Nat)
    (data left : List Complexity.Symbol) (valid : soundEdge data) :
    let written := fields.foldl (fun acc n => fieldOutput n acc) data
    ∃ fuel, afterMoves fuel
        ⟨2, ⟨fields.foldr fieldInput (List.replicate (3 * tagTriples) g ++ sep :: left), sep :: data⟩⟩ =
      some ⟨4, ⟨left, sep :: (List.replicate (3 * tagTriples) b ++
        sep :: (written ++ List.replicate (2 * tagTriples) b))⟩⟩ := by
  intro written
  have written_valid : ∀ (ns : List Nat) (xs : List Complexity.Symbol), soundEdge xs →
      soundEdge (ns.foldl (fun acc n => fieldOutput n acc) xs) := by
    intro ns
    induction ns with
    | nil => exact fun _ h => h
    | cons n ns ih => exact fun xs h => ih (fieldOutput n xs) (fieldOutput_valid n xs h)
  obtain ⟨a, first⟩ := print_separated_fields fields data
    (List.replicate (3 * tagTriples) g ++ sep :: left) valid
  obtain ⟨k, last⟩ := finish_tag_print tagTriples written left (written_valid fields data valid)
  exact ⟨a + k, afterMoves_add first last⟩

private theorem begin_selected_print (marks left data : List Complexity.Symbol)
    (markable : ∀ x ∈ marks, x = g ∨ x = .blank) (valid : soundEdge data) :
    ∃ fuel, afterMoves fuel ⟨0, ⟨marks ++ sep :: left, sep :: data⟩⟩ =
      some ⟨2, ⟨left, sep :: ((.blank :: marks).reverse.map printLeftLetter ++
        (data ++ [b, b]))⟩⟩ := by
  let combined := .blank :: marks
  let touched := data.reverse.map markedRightLetter ++ combined
  have enter : afterMoves 1 ⟨0, ⟨marks ++ sep :: left, sep :: data⟩⟩ =
      some (atPrintRight (combined ++ sep :: left) data) := rfl
  have scan := right_writes_end data (combined ++ sep :: left) [] valid (Or.inl rfl)
  rw [List.append_nil, scanRightLeft_eq data _ valid] at scan
  have returnAt (xs : List Complexity.Symbol) :
      afterMoves 1 ⟨2, ⟨xs ++ sep :: left, [g, b]⟩⟩ =
        some (printLeftStart xs left sep [b, b]) := by
    cases xs <;> rfl
  have clean : ∀ x ∈ touched, x = g ∨ x = .blank := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact markedRightLetter_scannable data valid x hx
    · rcases List.mem_cons.mp hx with rfl | h
      · exact Or.inr rfl
      · exact markable x h
  have back := print_left_prefix touched left sep [b, b] clean
  have recover : touched.reverse.map printLeftLetter =
      combined.reverse.map printLeftLetter ++ data := by
    simp only [touched, List.reverse_append, List.map_append, recover_right_marks data valid]
  rw [recover] at back
  have scans : afterMoves (data.length + 2) (atPrintRight (combined ++ sep :: left) data) =
      some ⟨2, ⟨touched ++ sep :: left, [g, b]⟩⟩ := by
    simpa only [touched, List.append_assoc] using scan
  refine ⟨1 + (data.length + 2) + 1 + touched.length, ?_⟩
  have chain := afterMoves_add (afterMoves_add (afterMoves_add enter scans) (returnAt touched)) back
  simpa only [combined, List.append_assoc] using chain

private theorem soundEdge_printed_marks (marks : List Complexity.Symbol) :
    soundEdge (marks.map printLeftLetter) := by
  intro x h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
  cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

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
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

private theorem restored_marks (spacers : Nat) (blocks : List (List Complexity.Symbol)) :
    let marks := covered (List.replicate spacers g) ([] :: [] :: blocks)
    ∃ earlier, (.blank :: marks).reverse.map printLeftLetter =
      earlier ++ [sep, sep] ++ List.replicate (([] :: [] :: blocks).length + 1 + spacers) b ++ [sep] := by
  simp only
  rw [covered_layout]
  have recoverGreen (n : Nat) : ((List.replicate n g).reverse.map printLeftLetter) =
      List.replicate n b := by
    simp [printLeftLetter]
  refine ⟨((blocks.flatMap fun block => Complexity.Symbol.blank :: block) ++
    [Complexity.Symbol.blank]).reverse.map printLeftLetter, ?_⟩
  simp only [List.flatMap_cons, List.singleton_append, List.cons_append, List.reverse_cons,
    List.reverse_append, List.reverse_nil, List.map_append, List.map_cons, List.map_nil,
    printLeftLetter, recoverGreen]
  have frame (n : Nat) : List.replicate spacers b ++ (List.replicate n b ++ [sep]) =
      List.replicate (n + spacers) b ++ [sep] := by
    rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_comm spacers]
  simp only [List.append_assoc, List.cons_append, List.nil_append, frame]

/-- Given the divider decomposition that selects a letter row, the
actual transitions reach the restoration state with the appended
letter and the untouched old data suffix. -/
theorem indexed_letter_begins_restore {q : Nat} (a : Fin q)
    (used left data : List Complexity.Symbol) (blocks : List (List Complexity.Symbol))
    (markable : ∀ x ∈ used, x = g ∨ x = .blank) (green : ∀ block ∈ blocks, ∀ x ∈ block, x = g)
    (valid : soundEdge data) :
    let earlier := sep :: (List.replicate (12 * a.val + 2) g ++ sep :: sep :: sep :: left)
    let marks := (.blank :: covered used blocks).reverse.map printLeftLetter
    ∃ fuel, afterMoves fuel
        ⟨0, ⟨used ++ sep :: dividers earlier blocks,
          List.replicate (blocks.length + 1) b ++ sep :: (data ++ [b])⟩⟩ =
      some ⟨4, ⟨left, sep :: sep :: sep :: (List.replicate (12 * a.val + 2) b ++
        sep :: (marks ++ data ++ List.replicate (8 * a.val + 3) b ++ [sep, b]))⟩⟩ := by
  intro earlier marks
  let remaining := List.replicate (12 * a.val + 2) g ++ sep :: sep :: sep :: left
  have indexed := index_production_prefix blocks used earlier (sep :: (data ++ [b])) markable green
  have markerOK := covered_scannable used blocks markable green
  have dataOK := soundEdge_append data [b] valid (soundEdge_zeros 1)
  obtain ⟨scanTicks, scan⟩ := begin_selected_print (covered used blocks) remaining (data ++ [b])
    markerOK dataOK
  let suffix := marks ++ ((data ++ [b]) ++ [b, b])
  have suffixOK : soundEdge suffix := soundEdge_append _ _ (soundEdge_printed_marks _)
    (soundEdge_append _ _ dataOK (soundEdge_zeros 2))
  obtain ⟨printTicks, printed⟩ := print_letter_row a suffix (sep :: left) suffixOK
  have turn : afterMoves 1 (⟨2, ⟨sep :: left,
      sep :: sep :: b :: b :: (List.replicate (12 * a.val) b ++
        sep :: (suffix ++ List.replicate (8 * a.val) b ++ [sep, b]))⟩⟩ : Configuration) =
      some ⟨4, ⟨left, sep :: sep :: sep :: b :: b :: (List.replicate (12 * a.val) b ++
        sep :: (suffix ++ List.replicate (8 * a.val) b ++ [sep, b]))⟩⟩ := rfl
  have rowRun : List.replicate (12 * a.val + 2) b = b :: b :: List.replicate (12 * a.val) b :=
    rfl
  have last : List.replicate (8 * a.val + 3) b = [b, b, b] ++ List.replicate (8 * a.val) b := by
    change List.replicate (8 * a.val + 3) b = List.replicate 3 b ++ List.replicate (8 * a.val) b
    rw [List.replicate_append_replicate, Nat.add_comm]
  have path := afterMoves_add (afterMoves_add (afterMoves_add indexed scan) printed) turn
  exact ⟨_, by
    simpa only [rowRun, last, suffix, List.append_assoc, List.cons_append, List.nil_append]
      using path⟩

private def greenRows (rows : List Nat) : List (List Complexity.Symbol) :=
  rows.map fun n => List.replicate (n * 2) g

private theorem evenBlocks_join (bit : Complexity.Symbol) (xs ys : List Nat)
    (tail : List Complexity.Symbol) :
    evenBlocks bit (xs ++ ys) tail = evenBlocks bit xs (evenBlocks bit ys tail) := by
  induction xs with
  | nil => rfl
  | cons n xs ih => simp only [List.cons_append, evenBlocks, ih]

private theorem restoredLeft_join (xs ys : List Nat) (left : List Complexity.Symbol) :
    restoredLeft (xs ++ ys) left = restoredLeft ys (restoredLeft xs left) := by
  induction xs generalizing left with
  | nil => rfl
  | cons n xs ih => simp only [List.cons_append, restoredLeft, ih]

private theorem markRows (rows : List Nat) (tail : List Complexity.Symbol) :
    ((greenRows rows).flatMap (fun row => .blank :: row)).reverse.map printLeftLetter ++ tail =
      evenBlocks b rows.reverse tail := by
  induction rows generalizing tail with
  | nil => rfl
  | cons n rows ih =>
    have digits : (List.replicate (n * 2) g).reverse.map printLeftLetter =
        List.replicate (n * 2) b := by simp [printLeftLetter]
    change ((.blank :: List.replicate (n * 2) g) ++
      (greenRows rows).flatMap (fun row => .blank :: row)).reverse.map printLeftLetter ++ tail =
      evenBlocks b (n :: rows).reverse tail
    simp only [List.reverse_append,
      List.reverse_cons, List.map_append, List.map_cons, List.map_nil, printLeftLetter,
      digits, evenBlocks_join, evenBlocks, List.cons_append,
      List.nil_append, List.append_assoc]
    exact ih _

private theorem indexedMarks (rows : List Nat) (spacers : Nat)
    (tail : List Complexity.Symbol) :
    (.blank :: covered (List.replicate (2 * spacers) g) (greenRows rows)).reverse.map
        printLeftLetter ++ tail =
      sep :: evenBlocks b rows.reverse
        (List.replicate (2 * spacers + (rows.length + 1)) b ++ sep :: tail) := by
  rw [covered_layout]
  have greens (n : Nat) : (List.replicate n g).reverse.map printLeftLetter =
      List.replicate n b := by simp [printLeftLetter]
  have length : (greenRows rows).length = rows.length := by simp [greenRows]
  rw [length]
  have merge : List.replicate (2 * spacers) b ++ List.replicate (rows.length + 1) b =
      List.replicate (2 * spacers + (rows.length + 1)) b := List.replicate_append_replicate
  simp only [List.reverse_cons, List.reverse_append, List.map_append, List.map_cons, List.map_nil,
    printLeftLetter, greens, List.singleton_append, List.cons_append, List.nil_append,
    List.append_assoc]
  rw [← List.append_assoc (List.replicate (2 * spacers) b), merge]
  exact congrArg (sep :: ·) (markRows rows _)

private theorem restored_dividers (rows : List Nat) (left : List Complexity.Symbol) :
    restoredLeft rows.reverse (sep :: left) = sep :: dividers left (greenRows rows) := by
  induction rows with
  | nil => rfl
  | cons n rows ih =>
    rw [List.reverse_cons, restoredLeft_join, ih] <;> rfl

/-- Index an odd-length letter representation to a row whose intervening
green runs are all even. Printing appends the ordinary encoding, and
restoration recovers the full production text and an even spacer. -/
theorem rotate_selected_letter {q : Nat} (a : Fin q) (index spacers : Nat)
    (rows : List Nat) (left data : List Complexity.Symbol)
    (count : rows.length = 2 * index) (valid : soundEdge data) :
    let earlier := sep :: (List.replicate (12 * a.val + 2) g ++ sep :: sep :: sep :: left)
    let program := sep :: dividers earlier (greenRows rows)
    ∃ fuel, afterMoves fuel
        ⟨0, ⟨List.replicate (2 * spacers) g ++ program,
          List.replicate (2 * index + 1) b ++ sep :: (data ++ [b])⟩⟩ =
      some ⟨0, ⟨List.replicate (2 * (spacers + index + 1)) g ++ program,
        data ++ aData a ++ [b]⟩⟩ := by
  intro earlier program
  have markable (x : Complexity.Symbol) (h : x ∈ List.replicate (2 * spacers) g) :
      x = g ∨ x = .blank := Or.inl (List.eq_of_mem_replicate h)
  have green (block : List Complexity.Symbol) (hb : block ∈ greenRows rows)
      (x : Complexity.Symbol) (hx : x ∈ block) : x = g := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact List.eq_of_mem_replicate hx
  obtain ⟨ticks, printed⟩ := indexed_letter_begins_restore a (List.replicate (2 * spacers) g)
    left data (greenRows rows) markable green valid
  let more := [0, 0, 0, 6 * a.val + 1, 0] ++ rows.reverse
  let half := spacers + index
  let out := data ++ aData a ++ [b]
  have suffix : data ++ List.replicate (8 * a.val + 3) b ++ [sep, b] = out := by
    simp [out, aData, List.append_assoc]
  have rowDigits : (6 * a.val + 1) * 2 = 12 * a.val + 2 := by omega
  have oddSpan : List.replicate (2 * spacers + (rows.length + 1)) b =
      List.replicate (half * 2) b ++ [b] := by
    change List.replicate (2 * spacers + (rows.length + 1)) b =
      List.replicate (half * 2) b ++ List.replicate 1 b
    have length : 2 * spacers + (rows.length + 1) = half * 2 + 1 := by
      rw [count]
      dsimp only [half]
      omega
    rw [length, List.replicate_append_replicate]
  rw [show (greenRows rows).length = 2 * index by simpa [greenRows] using count] at printed
  have markShape : (.blank :: covered (List.replicate (2 * spacers) g) (greenRows rows)).reverse.map
      printLeftLetter ++ data ++ List.replicate (8 * a.val + 3) b ++ [sep, b] =
      sep :: evenBlocks b rows.reverse (List.replicate (half * 2) b ++ b :: sep :: out) := by
    calc
      _ = (.blank :: covered (List.replicate (2 * spacers) g) (greenRows rows)).reverse.map
          printLeftLetter ++ out := by rw [← suffix]; simp only [List.append_assoc]
      _ = _ := by
        rw [indexedMarks, oddSpan]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
  have transition : afterMoves ticks
      ⟨0, ⟨List.replicate (2 * spacers) g ++ program,
        List.replicate (2 * index + 1) b ++ sep :: (data ++ [b])⟩⟩ =
      some ⟨4, ⟨left, evenBlocks b more (List.replicate (half * 2) b ++ b :: sep :: out)⟩⟩ := by
    simp only [program, earlier, more, evenBlocks_join, evenBlocks, Nat.zero_mul,
      List.replicate_zero, List.nil_append, rowDigits]
    rw [← markShape]
    exact printed
  have restored := restore_production_prefix more half left out
  have production : restoredLeft more left = program := by
    rw [show more = [0, 0, 0, 6 * a.val + 1] ++ (0 :: rows.reverse) by rfl, restoredLeft_join]
    simp only [restoredLeft, Nat.zero_mul, List.replicate_zero, List.nil_append, rowDigits]
    exact restored_dividers rows earlier
  have pad : g :: g :: List.replicate (half * 2) g = List.replicate (2 * (spacers + index + 1)) g := by
    have h : 2 * (spacers + index + 1) = half * 2 + 2 := by dsimp [half]; omega
    rw [h] <;> rfl
  have path := afterMoves_add transition restored
  have leftPad : g :: g :: (List.replicate (half * 2) g ++ restoredLeft more left) =
      List.replicate (2 * (spacers + index + 1)) g ++ program := by
    rw [← List.cons_append, ← List.cons_append, pad, production]
  rw [leftPad] at path
  exact ⟨_, path⟩

private theorem intercalate_snoc (gap : List Complexity.Symbol)
    (rows : List (List Complexity.Symbol)) (nonempty : rows ≠ []) (last : List Complexity.Symbol) :
    gap.intercalate (rows ++ [last]) = gap.intercalate rows ++ gap ++ last := by
  induction rows with
  | nil => exact False.elim (nonempty rfl)
  | cons row rows ih =>
    cases rows with
    | nil => simp
    | cons next rows =>
      simp only [List.cons_append, List.intercalate_cons_cons] at ih ⊢
      rw [ih (by simp)]
      simp only [List.append_assoc]

private theorem intercalate_rev (gap : List Complexity.Symbol)
    (rows : List (List Complexity.Symbol)) :
    (gap.intercalate rows).reverse = gap.reverse.intercalate (rows.reverse.map List.reverse) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases rows with
    | nil => simp only [List.intercalate_singleton, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.map_singleton]
    | cons next rows =>
      have tailNonempty : ((next :: rows).reverse.map List.reverse) ≠ [] := by simp
      calc
        _ = (gap.intercalate (next :: rows)).reverse ++ gap.reverse ++ row.reverse := by
          simp only [List.intercalate_cons_cons, List.reverse_append, List.append_assoc]
        _ = gap.reverse.intercalate (((next :: rows).reverse.map List.reverse) ++ [row.reverse]) := by
          rw [ih, intercalate_snoc _ _ tailNonempty]
        _ = _ := by
          rw [show (row :: next :: rows).reverse = (next :: rows).reverse ++ [row] from
            List.reverse_cons, List.map_append, List.map_singleton]

private def reversedLetterRow (a : Nat) : List Complexity.Symbol :=
  sep :: (List.replicate (12 * a + 2) g ++ List.replicate 5 sep)

private theorem finRange_values (q : Nat) : (List.finRange q).map Fin.val = List.range q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.finRange_succ_last, List.range_succ, List.map_append, List.map_map]
    have same : ((fun x : Fin (q + 1) => x.val) ∘ Fin.castSucc) = Fin.val := by funext x; rfl
    rw [same, ih] <;> rfl

private theorem reverse_letter_section (q : Nat) :
    (([sep, sep].intercalate (((List.finRange q).reverse).map aRule)) ++ [sep, sep, sep]).reverse =
      [sep, sep, sep] ++ [sep, sep].intercalate ((List.range q).map reversedLetterRow) := by
  have row (a : Fin q) : (aRule a).reverse = reversedLetterRow a.val := by
    simp [aRule, reversedLetterRow, List.reverse_append, List.append_assoc]
  have rows : (((List.finRange q).reverse).map aRule).reverse.map List.reverse =
      (List.range q).map reversedLetterRow := by
    rw [← List.map_reverse, List.reverse_reverse, List.map_map, ← finRange_values, List.map_map]
    apply congrArg (fun f => (List.finRange q).map f)
    funext a
    exact row a
  rw [List.reverse_append, intercalate_rev, rows] <;> rfl

private theorem dividers_join (xs ys : List (List Complexity.Symbol)) (left : List Complexity.Symbol) :
    dividers (dividers left ys) xs = dividers left (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons block xs ih => simp only [List.cons_append, dividers, ih]

private def skippedLetter (a : Nat) : List Nat := 0 :: (6 * a + 1) :: List.replicate 6 0

private theorem ordinary_selection (prior later : List Nat) (a : Nat)
    (tail : List Complexity.Symbol) :
    ∃ left, [sep, sep].intercalate ((prior ++ a :: later).map reversedLetterRow) ++ tail =
      dividers
        (sep :: (List.replicate (12 * a + 2) g ++ sep :: sep :: sep :: left))
        (greenRows (prior.flatMap skippedLetter)) := by
  induction prior with
  | nil =>
    cases later with
    | nil =>
      refine ⟨[sep, sep] ++ tail, ?_⟩
      simp [reversedLetterRow, greenRows, dividers, List.append_assoc]
    | cons next later =>
      refine ⟨[sep, sep, sep, sep] ++
        [sep, sep].intercalate ((next :: later).map reversedLetterRow) ++ tail, ?_⟩
      simp [reversedLetterRow, greenRows, dividers, List.append_assoc]
  | cons n prior ih =>
    obtain ⟨left, rest⟩ := ih
    have nonempty : ((prior ++ a :: later).map reversedLetterRow) ≠ [] := by simp
    have part : greenRows ((n :: prior).flatMap skippedLetter) =
        greenRows (skippedLetter n) ++ greenRows (prior.flatMap skippedLetter) := by
      simp only [List.flatMap_cons, greenRows, List.map_append]
    have skippedRowLayout (suffix : List Complexity.Symbol) :
        reversedLetterRow n ++ [sep, sep] ++ suffix =
          dividers suffix (greenRows (skippedLetter n)) := by
      have span : (6 * n + 1) * 2 = 12 * n + 2 := by omega
      simp [reversedLetterRow, greenRows, skippedLetter, dividers, span, List.append_assoc]
    refine ⟨left, ?_⟩
    change [sep, sep].intercalate (reversedLetterRow n ::
      (prior ++ a :: later).map reversedLetterRow) ++ tail = _
    rw [List.intercalate_cons_of_ne_nil nonempty]
    simp only [List.append_assoc]
    rw [rest, part, ← dividers_join, ← skippedRowLayout]
    simp only [List.append_assoc]

private theorem skipped_count (prior : List Nat) :
    (prior.flatMap skippedLetter).length = 8 * prior.length := by
  induction prior with
  | nil => rfl
  | cons a prior ih =>
    simp only [List.flatMap_cons, List.length_append, skippedLetter, List.length_cons,
      List.length_replicate, ih]
    omega

private theorem ascending_at {q : Nat} (a : Fin q) :
    List.range q = List.range a.val ++ a.val :: List.range' (a.val + 1) (q - (a.val + 1)) := by
  have sum : a.val + 1 + (q - (a.val + 1)) = q := Nat.add_sub_of_le a.isLt
  calc
    _ = List.range (a.val + 1) ++ List.range' (a.val + 1) (q - (a.val + 1)) := by
      simpa only [List.range_eq_range', Nat.zero_add, sum] using
        (List.range'_append_1 (s := 0) (m := a.val + 1) (n := q - (a.val + 1))).symm
    _ = _ := by rw [List.range_succ, List.append_assoc] <;> rfl

/-- The nearest letter section of the actual production tape has the
divider decomposition selected by a leading ordinary letter. -/
theorem ordinary_letter_selection {q h : Nat} (p : Input q h) (a : Fin q) :
    ∃ rows left, rows.length = 2 * (4 * a.val + 1) ∧
      (productionTape p).reverse = sep :: dividers
        (sep :: (List.replicate (12 * a.val + 2) g ++ sep :: sep :: sep :: left))
        (greenRows rows) := by
  let letters := (List.finRange q).reverse
  let letterSection := [sep, sep].intercalate (letters.map aRule) ++ [sep, sep, sep]
  let mixed := (List.finRange (h - 1)).reverse.flatMap fun tag =>
    letters.map fun letter => actionRule (p.productions tag letter)
  let actions := if mixed.isEmpty then [] else [sep].intercalate mixed ++ [sep, sep]
  let tail := ([.blank, g, b, sep, sep] ++ letterSection ++ actions).reverse
  obtain ⟨left, selected⟩ := ordinary_selection (List.range a.val)
    (List.range' (a.val + 1) (q - (a.val + 1))) a.val tail
  let rows := 0 :: 0 :: (List.range a.val).flatMap skippedLetter
  refine ⟨rows, left, ?_, ?_⟩
  · simp only [rows, List.length_cons, skipped_count, List.length_range]
    omega
  · change (([.blank, g, b, sep, sep] ++ letterSection ++ actions) ++ letterSection).reverse = _
    have reverseSection : letterSection.reverse = [sep, sep, sep] ++
        [sep, sep].intercalate ((List.range q).map reversedLetterRow) :=
      reverse_letter_section q
    rw [List.reverse_append, reverseSection, ascending_at a, List.append_assoc [sep, sep, sep],
      selected] <;> rfl

private theorem rotated_has_letter {q : Nat} (before after : List (Fin q)) (a : Fin q) :
    before ≠ [] ∨ after ++ [a] ≠ [] := by
  right
  simp

private theorem any_before_blocks {q h : Nat} (before : List (Fin q × Bool)) :
    soundEdge (before.flatMap (beforeBlock h)) := by
  induction before with
  | nil => exact fun _ h => nomatch h
  | cons item before ih =>
    rw [List.flatMap_cons]
    refine soundEdge_append _ _ ?_ ih
    have block (n : Nat) : soundEdge (List.replicate n b ++ [sep]) :=
      soundEdge_append _ _ (soundEdge_zeros n) (soundEdge_cons _ _ (Or.inr rfl)
        (fun _ h => nomatch h))
    unfold beforeBlock
    split
    · exact block _
    · exact block _

private theorem suffix_edge {q h : Nat} (p : Input q h) (before : List (Fin q × Bool)) :
    soundEdge (before.flatMap (beforeBlock h) ++ eData q p.tag ++ p.afterTag.flatMap aData) := by
  have tag : soundEdge (eData q p.tag) := by
    unfold eData
    split
    · exact soundEdge_append _ _ (soundEdge_zeros _) (soundEdge_cons _ _ (Or.inr rfl)
        (fun _ h => nomatch h))
    · exact soundEdge_zeros _
  have suffix (letters : List (Fin q)) : soundEdge (letters.flatMap aData) := by
    induction letters with
    | nil => exact fun _ h => nomatch h
    | cons a letters ih =>
      rw [List.flatMap_cons]
      exact soundEdge_append _ _ (soundEdge_append _ _ (soundEdge_zeros _)
        (soundEdge_cons _ _ (Or.inr rfl) (fun _ h => nomatch h))) ih
  exact soundEdge_append _ _ (soundEdge_append _ _ (any_before_blocks before) tag) (suffix p.afterTag)

private theorem rotate_leading_block {q h : Nat} (p : Input q h) (c : Configuration)
    (a : Fin q) (extended : Bool) (before : List (Fin q × Bool)) (spacers index : Nat)
    (entry : ConfigEquivalent c (synchronizedConfig p ((a, extended) :: before) spacers))
    (block : beforeBlock h (a, extended) = List.replicate (2 * index + 1) b ++ [sep])
    (selected : ∃ rows left, rows.length = 2 * index ∧
      (productionTape p).reverse = sep :: dividers
        (sep :: (List.replicate (12 * a.val + 2) g ++ sep :: sep :: sep :: left))
        (greenRows rows)) :
    let next := { p with
      beforeTag := before.map Prod.fst
      afterTag := p.afterTag ++ [a]
      hasLetter := rotated_has_letter _ _ a }
    ∃ fuel after, 0 < fuel ∧ afterMoves fuel c = some after ∧ Synchronized next after ∧
      ∀ n, n ≤ fuel → Complexity.run biTagReference n c = none := by
  intro next
  obtain ⟨rows, left, count, production⟩ := selected
  let data := before.flatMap (beforeBlock h) ++ eData q p.tag ++ p.afterTag.flatMap aData
  obtain ⟨ticks, moves⟩ := rotate_selected_letter a index spacers rows left data count
    (suffix_edge p before)
  have exactStart :
      afterMoves ticks (synchronizedConfig p ((a, extended) :: before) spacers) =
        some (synchronizedConfig next before (spacers + index + 1)) := by
    rw [← production] at moves
    have sameProgram : productionTape next = productionTape p := rfl
    simp only [synchronizedConfig, sameProgram, show biTagReference.start = 0 from rfl]
    simpa only [List.reverse_append, List.reverse_replicate, List.flatMap_cons,
      block, List.flatMap_append, List.flatMap_singleton, List.flatMap_nil, List.nil_append,
      next, data, List.cons_append, List.append_assoc] using moves
  have positive : 0 < ticks := by
    by_contra no
    have zero : ticks = 0 := by omega
    rw [zero, afterMoves] at exactStart
    have wrong := congrArg (fun cfg : Configuration => cfg.tape.left.length) (Option.some.inj exactStart)
    simp only [synchronizedConfig, List.reverse_append, List.length_reverse, List.length_append,
      List.length_replicate, next, productionTape] at wrong
    omega
  obtain ⟨after, ran, good⟩ := afterMoves_equivalent ⟨entry.1.symm, entry.2.symm⟩ exactStart
  exact ⟨ticks, after, positive, ran, ⟨before, _, rfl, ⟨good.1.symm, good.2.symm⟩⟩,
    fun n hn => run_none_before ran hn⟩

/-- An ordinary leading letter rotates to the end and the machine returns
to a synchronized configuration without an earlier halt. -/
theorem ordinary_letter_step {q h : Nat} (p : Input q h) (c : Configuration)
    (a : Fin q) (before : List (Fin q × Bool)) (spacers : Nat)
    (entry : ConfigEquivalent c (synchronizedConfig p ((a, false) :: before) spacers)) :
    let next := { p with
      beforeTag := before.map Prod.fst
      afterTag := p.afterTag ++ [a]
      hasLetter := rotated_has_letter _ _ a }
    ∃ fuel after, 0 < fuel ∧ afterMoves fuel c = some after ∧ Synchronized next after ∧
      ∀ n, n ≤ fuel → Complexity.run biTagReference n c = none := by
  refine rotate_leading_block p c a false before spacers (4 * a.val + 1) entry ?_
    (ordinary_letter_selection p a)
  simp only [beforeBlock, Bool.false_eq_true, if_false, aData]
  rw [show 2 * (4 * a.val + 1) + 1 = 8 * a.val + 3 by omega]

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
  have indexedRows : isIndexText aRowsBody := by
    apply isIndexText_intercalate _ _ (isIndexText_sep 2)
    intro row member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
    exact letter_rule_indexable a
  have indexed : isIndexText interior :=
    isIndexText_append _ _ (isIndexText_append _ _
      (isIndexText_append _ _ (isIndexText_sep 1) indexedA) indexedE) indexedRows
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
  simpa only [textCount, List.append_assoc, List.cons_append, List.singleton_append,
    List.nil_append] using halt

private theorem empty_blank_padding (symbols : List Complexity.Symbol)
    (blank : Complexity.BlankEq [] symbols) :
    symbols = List.replicate symbols.length .blank := by
  induction symbols with
  | nil => rfl
  | cons a symbols ih =>
    have head : Complexity.Symbol.blank = a := blank.head
    subst a
    have rest : Complexity.BlankEq [] symbols := blank.drop_one
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (.blank :: ·) (ih rest)

private theorem trailing_blank_padding (text symbols : List Complexity.Symbol)
    (same : Complexity.BlankEq (text ++ [b]) symbols) :
    ∃ padding, symbols = (text ++ [b]) ++ List.replicate padding .blank := by
  induction text generalizing symbols with
  | nil =>
    cases symbols with
    | nil =>
      have impossible : b = Complexity.Symbol.blank := same.head
      cases impossible
    | cons a symbols =>
      have head : b = a := same.head
      subst a
      exact ⟨symbols.length, congrArg (b :: ·) (empty_blank_padding symbols same.drop_one)⟩
  | cons a text ih =>
    cases symbols with
    | nil =>
      obtain ⟨n, impossible⟩ := ih [] same.drop_one
      simp [List.append_assoc] at impossible
    | cons a' symbols =>
      have head : a = a' := same.head
      subst a'
      obtain ⟨n, suffix⟩ := ih symbols same.drop_one
      exact ⟨n, congrArg (a :: ·) suffix⟩

/-- Any synchronized configuration with the terminal tag at its head
has the same true halt and delimited payload. Explicit harmless blanks
at the far end of the actual right tape are retained. -/
theorem synchronized_terminal_halts {q h : Nat} (p : Input q h) (c : Configuration)
    (letters : 0 < q) (tags : 2 ≤ h) (atHead : p.beforeTag = [])
    (terminal : p.tag.val + 1 = h) (sync : Synchronized p c) :
    ∃ fuel tape earlier spacers padding, Complexity.run biTagReference fuel c = some (true, tape) ∧
      tape.right = (.blank :: b :: b :: (earlier ++ [sep, sep] ++
        List.replicate (8 * q * (h + 1) + 5 + 2 * spacers) b ++ [sep] ++
        p.afterTag.flatMap aData ++ [b, b, b])) ++ List.replicate padding .blank := by
  obtain ⟨before, spacers, emptyBefore, shape⟩ := sync
  have empty : before = [] := by
    rw [atHead] at emptyBefore
    cases before with
    | nil => rfl
    | cons head tail => simp at emptyBefore
  subst before
  let canon := { p with spacerBlocks := spacers }
  have loaded : load canon = synchronizedConfig p [] spacers := by
    simp [load, synchronizedConfig, dataTape, atHead, canon, productionTape]
  rw [← loaded] at shape
  obtain ⟨fuel, earlier, exactHalt⟩ := loaded_terminal_halts canon letters tags atHead terminal
  let runPrefix := .blank :: b :: b :: (earlier ++ [sep, sep] ++
    List.replicate (8 * q * (h + 1) + 5 + 2 * spacers) b ++ [sep] ++ p.afterTag.flatMap aData ++ [b, b])
  let target : Complexity.Tape := ⟨[], runPrefix ++ [b]⟩
  have paddedRun : Complexity.run biTagReference fuel (load canon) = some (true, target) := by
    simpa only [target, runPrefix, canon, List.cons_append, List.nil_append, List.append_assoc]
      using exactHalt
  rcases c with ⟨q₀, tape₀⟩
  rcases shape with ⟨sameState, equivalent⟩
  change q₀ = (load canon).state at sameState
  subst q₀
  obtain ⟨tape, halted, eqTape⟩ := Complexity.run_some_of_equivalent biTagReference fuel
    (load canon).state (load canon).tape tape₀ equivalent.symm true target paddedRun
  obtain ⟨padding, right⟩ := trailing_blank_padding runPrefix tape.right eqTape.2
  exact ⟨fuel, tape, earlier, spacers, padding, halted, by
    simpa only [runPrefix, List.append_assoc, List.cons_append, List.nil_append] using right⟩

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

private def EvenDividerText (text : List Complexity.Symbol) : Prop :=
  ∃ runs, text = dividers [] (greenRows runs)

private theorem dividers_append_suffix (rows : List (List Complexity.Symbol))
    (suffix : List Complexity.Symbol) : dividers [] rows ++ suffix = dividers suffix rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp only [dividers, List.append_assoc, List.cons_append, ih]

private theorem EvenDividerText.append {first second : List Complexity.Symbol}
    (hfirst : EvenDividerText first) (hsecond : EvenDividerText second) :
    EvenDividerText (first ++ second) := by
  obtain ⟨a, rfl⟩ := hfirst
  obtain ⟨z, rfl⟩ := hsecond
  refine ⟨a ++ z, ?_⟩
  rw [dividers_append_suffix, dividers_join]
  simp only [greenRows, List.map_append]

private theorem EvenDividerText.intercalate (gap : List Complexity.Symbol)
    (rows : List (List Complexity.Symbol)) (gapEven : EvenDividerText gap)
    (even : ∀ row ∈ rows, EvenDividerText row) : EvenDividerText (gap.intercalate rows) := by
  induction rows with
  | nil => exact ⟨[], rfl⟩
  | cons head tail ih =>
    have first := even head List.mem_cons_self
    cases tail with
    | nil => simpa only [List.intercalate_singleton] using first
    | cons next rest =>
      rw [List.intercalate_cons_cons]
      simp only [List.append_assoc]
      exact first.append (gapEven.append
        (ih fun row member => even row (List.mem_cons_of_mem _ member)))

private theorem reverse_action_even {q h : Nat} (rule : Production q h) :
    EvenDividerText (actionRule rule).reverse := by
  let tagRun (tag : Fin h) := (if tag.val + 1 = h then 6 * q + 4 else 0) + 6 * q * (tag.val + 1)
  have tagCount (tag : Fin h) : tagRun tag * 2 =
      (if tag.val + 1 = h then 12 * q + 8 else 0) + 12 * q * (tag.val + 1) := by
    have mul : (6 * q * (tag.val + 1)) * 2 = 12 * q * (tag.val + 1) := by
      change (6 * q * (tag.val + 1)) * 2 = (2 * 6) * q * (tag.val + 1)
      ac_rfl
    by_cases last : tag.val + 1 = h
    · simp only [tagRun, if_pos last, Nat.add_mul, mul] <;> omega
    · simp only [tagRun, if_neg last, Nat.zero_add, mul]
  have letterCount (a : Fin q) : (6 * a.val + 1) * 2 = 12 * a.val + 2 := by omega
  have extendedCount (a : Fin q) : (6 * (h * q) + 6 * a.val + 4) * 2 =
      12 * h * q + 12 * a.val + 8 := by
    rw [show 12 * h * q = 12 * (h * q) by rw [Nat.mul_assoc]]
    omega
  cases rule with
  | one a tag =>
    refine ⟨[0, 6 * a.val + 1, 0, tagRun tag, 0, 0, 0], ?_⟩
    simp only [actionRule, greenRows, dividers, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, tagCount, letterCount,
      Nat.zero_mul, List.replicate_zero, List.append_nil] <;> rfl
  | two first second tag =>
    refine ⟨[0, 6 * first.val + 1, 0, 6 * (h * q) + 6 * second.val + 4, 0, tagRun tag, 0], ?_⟩
    simp only [actionRule, greenRows, dividers, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, tagCount, letterCount, extendedCount,
      Nat.zero_mul, List.replicate_zero, List.append_nil] <;> rfl

private theorem reverse_letter_even {q : Nat} (a : Fin q) :
    EvenDividerText (aRule a).reverse := by
  refine ⟨[0, 6 * a.val + 1, 0, 0, 0, 0], ?_⟩
  have span : (6 * a.val + 1) * 2 = 12 * a.val + 2 := by omega
  simp only [aRule, greenRows, dividers, List.map_cons, List.map_nil, List.reverse_append,
    List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_assoc, span, Nat.zero_mul, List.replicate_zero,
    List.append_nil] <;> rfl

private theorem even_dividers_count (rows : List Nat) (suffix : List Complexity.Symbol) :
    countDividers (dividers suffix (greenRows rows)) = rows.length + countDividers suffix := by
  have green (block : List Complexity.Symbol) (member : block ∈ greenRows rows) : isGreen block := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    exact fun _ h => List.eq_of_mem_replicate h
  simpa only [greenRows, List.length_map] using dividers_count _ suffix green

/-- An extended leading letter indexes its copy in the far letter section.
All runs passed on the way have even length, so the same restoration
lemma applies as for an ordinary leading letter. -/
theorem extended_letter_selection {q h : Nat} (p : Input q h) (a : Fin q) (tags : 2 ≤ h) :
    ∃ rows left, rows.length = 2 * (4 * h * q + 4 * a.val + 2) ∧
      (productionTape p).reverse = sep :: dividers
        (sep :: (List.replicate (12 * a.val + 2) g ++ sep :: sep :: sep :: left))
        (greenRows rows) := by
  let as := (List.finRange q).reverse
  let aRows := as.map aRule
  let eRows := (List.finRange (h - 1)).reverse.flatMap fun tag =>
    as.map fun a => actionRule (p.productions tag a)
  let letterSection := [sep, sep].intercalate aRows ++ [sep, sep, sep]
  let mixed := [sep].intercalate eRows ++ [sep, sep]
  let base := [Complexity.Symbol.blank, g, b, sep, sep]
  have letterCount : aRows.length = q := by simp [aRows, as]
  have letterNE : aRows ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at letterCount
    exact (Nat.ne_of_lt (Nat.zero_lt_of_lt a.isLt)) letterCount
  have actionCount : eRows.length = (h - 1) * q := by
    have lettersCount : as.length = q := by
      simp only [as, List.length_reverse, List.length_finRange]
    have rows (ts : List (Fin (h - 1))) :
        (ts.flatMap fun tag => as.map fun a => actionRule (p.productions tag a)).length =
          ts.length * q := by
      induction ts with
      | nil => simp
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, lettersCount, ih,
          List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    simpa only [eRows, List.length_reverse, List.length_finRange] using
      rows (List.finRange (h - 1)).reverse
  have actionNE : eRows ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at actionCount
    exact (Nat.ne_of_lt (Nat.mul_pos (by omega) (Nat.zero_lt_of_lt a.isLt))) actionCount
  have layout : (productionTape p).reverse = letterSection.reverse ++ mixed.reverse ++
      letterSection.reverse ++ base.reverse := by
    change (base ++ letterSection ++ (if eRows.isEmpty then [] else mixed) ++ letterSection).reverse = _
    simp only [List.isEmpty_eq_false_iff.mpr actionNE, Bool.false_eq_true, if_false,
      List.reverse_append, List.append_assoc]
  have nearText : EvenDividerText ([sep, sep].intercalate (aRows.reverse.map List.reverse)) := by
    refine EvenDividerText.intercalate _ _ ⟨[0, 0], rfl⟩ ?_
    intro row member
    obtain ⟨forward, occurs, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp occurs)
    exact reverse_letter_even i
  have middleText : EvenDividerText mixed.reverse := by
    have entries : EvenDividerText ([sep].intercalate (eRows.reverse.map List.reverse)) := by
      refine EvenDividerText.intercalate _ _ ⟨[0], rfl⟩ ?_
      intro row member
      obtain ⟨forward, occurs, rfl⟩ := List.mem_map.mp member
      obtain ⟨tag, _, forTag⟩ := List.mem_flatMap.mp (List.mem_reverse.mp occurs)
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp forTag
      exact reverse_action_even (p.productions tag i)
    change EvenDividerText (([sep].intercalate eRows ++ [sep, sep]).reverse)
    rw [List.reverse_append, intercalate_rev]
    exact (show EvenDividerText [sep, sep] from ⟨[0, 0], rfl⟩).append entries
  have lead : ∃ lead, letterSection.reverse ++ mixed.reverse = sep :: dividers [] (greenRows lead) := by
    have head : letterSection.reverse = sep :: ([sep, sep] ++
        [sep, sep].intercalate (aRows.reverse.map List.reverse)) := by
      simp only [letterSection, List.reverse_append, intercalate_rev]
      rfl
    obtain ⟨rows, count⟩ := (show EvenDividerText [sep, sep] from ⟨[0, 0], rfl⟩).append
      (nearText.append middleText)
    exact ⟨rows, by rw [head, List.cons_append, List.append_assoc, count]⟩
  obtain ⟨leadRows, lead⟩ := lead
  have nearCount : countDividers letterSection.reverse = 8 * q + 1 := by
    have n := nonempty_count aRows [sep, sep] 6 letterNE (by
      intro row member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact aRule_dividers i)
    rw [letterCount, show countDividers [sep, sep] = 2 by rfl] at n
    simp only [letterSection, countDividers, List.countP_reverse, List.countP_append]
    change countDividers ([sep, sep].intercalate aRows) + 3 = 8 * q + 1
    omega
  have midCount : countDividers mixed.reverse = 8 * ((h - 1) * q) + 1 := by
    have n := nonempty_count eRows [sep] 7 actionNE (by
      intro row member
      obtain ⟨tag, _, forTag⟩ := List.mem_flatMap.mp member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp forTag
      exact actionRule_dividers (p.productions tag i))
    rw [actionCount, show countDividers [sep] = 1 by rfl] at n
    simp only [mixed, countDividers, List.countP_reverse, List.countP_append]
    change countDividers ([sep].intercalate eRows) + 2 = 8 * ((h - 1) * q) + 1
    omega
  have leadCount : leadRows.length = 8 * h * q + 1 := by
    have total := congrArg countDividers lead
    have head (tail : List Complexity.Symbol) : countDividers (sep :: tail) =
        countDividers tail + 1 := List.countP_cons_of_pos rfl
    rw [dividers_count_add, nearCount, midCount, head, even_dividers_count] at total
    have expand : h = (h - 1) + 1 := by omega
    have expandedProduct : 8 * h * q = 8 * ((h - 1) * q) + 8 * q := by
      calc
        8 * h * q = 8 * ((h - 1) + 1) * q := congrArg (fun n => 8 * n * q) expand
        _ = _ := by ring
    rw [expandedProduct]
    change 8 * q + 1 + (8 * ((h - 1) * q) + 1) = leadRows.length + 0 + 1 at total
    omega
  obtain ⟨left, selected⟩ := ordinary_selection (List.range a.val)
    (List.range' (a.val + 1) (q - (a.val + 1))) a.val base.reverse
  let farRows := 0 :: 0 :: (List.range a.val).flatMap skippedLetter
  let boundary := sep :: (List.replicate (12 * a.val + 2) g ++ sep :: sep :: sep :: left)
  have far : letterSection.reverse ++ base.reverse = sep :: dividers boundary (greenRows farRows) := by
    rw [show letterSection.reverse = [sep, sep, sep] ++
      [sep, sep].intercalate ((List.range q).map reversedLetterRow) from reverse_letter_section q,
      ascending_at a]
    simp only [List.append_assoc]
    rw [selected] <;> rfl
  refine ⟨leadRows ++ 0 :: farRows, left, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, farRows, skipped_count,
      List.length_range, leadCount]
    have mul : 8 * h * q = 2 * (4 * h * q) := by
      rw [← Nat.mul_assoc 2 (4 * h) q, ← Nat.mul_assoc 2 4 h]
    omega
  · rw [layout, List.append_assoc (letterSection.reverse ++ mixed.reverse)]
    rw [lead, far, List.cons_append, dividers_append_suffix]
    change sep :: dividers (dividers boundary (greenRows (0 :: farRows))) (greenRows leadRows) = _
    rw [dividers_join]
    simp only [greenRows, List.map_append, boundary]

/-- An extended leading letter denotes the same source rotation as an
ordinary one. The fixed control writes its ordinary form at the end. -/
theorem extended_letter_step {q h : Nat} (p : Input q h) (c : Configuration)
    (a : Fin q) (before : List (Fin q × Bool)) (spacers : Nat) (tags : 2 ≤ h)
    (entry : ConfigEquivalent c (synchronizedConfig p ((a, true) :: before) spacers)) :
    let next := { p with
      beforeTag := before.map Prod.fst
      afterTag := p.afterTag ++ [a]
      hasLetter := rotated_has_letter _ _ a }
    ∃ fuel after, 0 < fuel ∧ afterMoves fuel c = some after ∧ Synchronized next after ∧
      ∀ n, n ≤ fuel → Complexity.run biTagReference n c = none := by
  refine rotate_leading_block p c a true before spacers (4 * h * q + 4 * a.val + 2) entry ?_
    (extended_letter_selection p a tags)
  have span : 8 * h * q + 8 * a.val + 5 = 2 * (4 * h * q + 4 * a.val + 2) + 1 := by
    have mul : 8 * h * q = 2 * (4 * h * q) := by
      rw [← Nat.mul_assoc 2 (4 * h) q, ← Nat.mul_assoc 2 4 h]
    omega
  simp only [beforeBlock, if_true, span]

private def markedFieldRuns (fields : List Nat) : List Nat :=
  fields.reverse.flatMap fun n => [0, 3 * n + 1]

private def appendedFieldRuns (fields : List Nat) : List Complexity.Symbol :=
  fields.flatMap fun n => List.replicate (4 * n) b ++ [sep, b]

private theorem evenBlocks_suffix (bit : Complexity.Symbol) (ns : List Nat)
    (data suffix : List Complexity.Symbol) :
    evenBlocks bit ns data ++ suffix = evenBlocks bit ns (data ++ suffix) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [evenBlocks, List.append_assoc, List.cons_append, ih]

private theorem writtenFields_shape (fields : List Nat) (data : List Complexity.Symbol) :
    (fields.map (· * 2)).foldl (fun acc n => fieldOutput n acc) data =
      evenBlocks b (markedFieldRuns fields) (data ++ appendedFieldRuns fields) := by
  induction fields generalizing data with
  | nil => simp [markedFieldRuns, appendedFieldRuns, evenBlocks]
  | cons n ns ih =>
    have count : 3 * (n * 2) = 6 * n := by omega
    have twice : 2 * (n * 2) = 4 * n := by omega
    have runLength : (3 * n + 1) * 2 = 6 * n + 2 := by omega
    have leading : List.replicate (6 * n + 2) b = b :: b :: List.replicate (6 * n) b := rfl
    have one : fieldOutput (n * 2) data =
        evenBlocks b [0, 3 * n + 1] (data ++ (List.replicate (4 * n) b ++ [sep, b])) := by
      simp only [fieldOutput, evenBlocks, count, twice, runLength, leading, Nat.zero_mul,
        List.replicate_zero, List.nil_append, List.cons_append, List.append_assoc]
    simp only [List.map_cons, List.foldl_cons, ih, one, markedFieldRuns, appendedFieldRuns,
      List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [evenBlocks_join, evenBlocks_suffix] <;> simp only [List.append_assoc]

private theorem restoredFields_shape (fields : List Nat) (left : List Complexity.Symbol) :
    restoredLeft (markedFieldRuns fields) (sep :: left) =
      sep :: (fields.map (· * 2)).foldr fieldInput left := by
  induction fields with
  | nil => rfl
  | cons n ns ih =>
    have runLength : (3 * n + 1) * 2 = 3 * (n * 2) + 2 := by omega
    simp only [markedFieldRuns, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      restoredLeft_join, List.map_cons, List.foldr_cons]
    rw [show restoredLeft (ns.reverse.flatMap fun i => [0, 3 * i + 1]) (sep :: left) =
      sep :: (ns.map (· * 2)).foldr fieldInput left from ih]
    simp only [restoredLeft, fieldInput, runLength, Nat.zero_mul, List.replicate_zero, List.nil_append]

/-- From a selected row with an unbroken output tag, printing and restoring
reach the next indexing state. The data suffix and every production cell
are retained, and the new spacer accounts for the complete indexed span. -/
theorem selected_action_unbroken_tag (fields rows : List Nat) (tagHalf index spacers : Nat)
    (left data : List Complexity.Symbol) (count : rows.length = 2 * index) (valid : soundEdge data) :
    let fieldLeft := (fields.map (· * 2)).foldr fieldInput
      (List.replicate (6 * tagHalf) g ++ sep :: left)
    let program := sep :: dividers (sep :: fieldLeft) (greenRows rows)
    let output := data ++ [b, b, b] ++ appendedFieldRuns fields ++ List.replicate (4 * tagHalf) b
    ∃ fuel, afterMoves fuel
        ⟨0, ⟨List.replicate (2 * spacers) g ++ program,
          List.replicate (2 * index + 1) b ++ sep :: (data ++ [b])⟩⟩ =
      some ⟨0, ⟨List.replicate (2 * (spacers + index + 1)) g ++ program, output⟩⟩ := by
  intro fieldLeft program output
  let spacer := List.replicate (2 * spacers) g
  let indexedRows := greenRows rows
  let marks := (.blank :: covered spacer indexedRows).reverse.map printLeftLetter
  let markedData := marks ++ (data ++ [b, b, b])
  have markable (x : Complexity.Symbol) (h : x ∈ spacer) : x = g ∨ x = .blank :=
    Or.inl (List.eq_of_mem_replicate h)
  have green (row : List Complexity.Symbol) (hr : row ∈ indexedRows)
      (x : Complexity.Symbol) (hx : x ∈ row) : x = g := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    exact List.eq_of_mem_replicate hx
  have coveredOK := covered_scannable spacer indexedRows markable green
  have dataOK := soundEdge_append data [b] valid (soundEdge_zeros 1)
  have markedOK : soundEdge markedData := soundEdge_append _ _ (soundEdge_printed_marks _)
    (soundEdge_append _ _ valid (soundEdge_zeros 3))
  have indexed := index_production_prefix indexedRows spacer (sep :: fieldLeft)
    (sep :: (data ++ [b])) markable green
  have rowCount : indexedRows.length = 2 * index := by simpa [indexedRows, greenRows] using count
  rw [rowCount] at indexed
  obtain ⟨scanTime, scan⟩ := begin_selected_print (covered spacer indexedRows) fieldLeft (data ++ [b])
    coveredOK dataOK
  have scan' : afterMoves scanTime
      ⟨0, ⟨covered spacer indexedRows ++ sep :: fieldLeft, sep :: (data ++ [b])⟩⟩ =
      some ⟨2, ⟨fieldLeft, sep :: markedData⟩⟩ := by
    simpa only [markedData, marks, List.append_assoc, List.cons_append, List.nil_append] using scan
  obtain ⟨printTime, printed⟩ := print_nonterminal_fields (fields.map (· * 2)) (tagHalf * 2)
    markedData left markedOK
  let half := spacers + index
  -- The leading blank in the marked region was printed as a separator.
  let restore := [0, 3 * tagHalf] ++ markedFieldRuns fields ++ (0 :: rows.reverse)
  have tagLength : 3 * (tagHalf * 2) = 6 * tagHalf := by omega
  have outputTag : 2 * (tagHalf * 2) = 4 * tagHalf := by omega
  have markTail : marks ++ output =
      sep :: evenBlocks b rows.reverse (List.replicate (half * 2) b ++ b :: sep :: output) := by
    have span : List.replicate (2 * spacers + (rows.length + 1)) b =
        List.replicate (half * 2) b ++ [b] := by
      change List.replicate (2 * spacers + (rows.length + 1)) b =
        List.replicate (half * 2) b ++ List.replicate 1 b
      have length : 2 * spacers + (rows.length + 1) = half * 2 + 1 := by
        rw [count]
        dsimp only [half]
        omega
      rw [length, List.replicate_append_replicate]
    change (.blank :: covered (List.replicate (2 * spacers) g) (greenRows rows)).reverse.map
      printLeftLetter ++ output = _
    rw [indexedMarks, span]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have printedShape :
      sep :: (List.replicate (3 * (tagHalf * 2)) b ++ sep ::
        ((fields.map (· * 2)).foldl (fun acc n => fieldOutput n acc) markedData ++
          List.replicate (2 * (tagHalf * 2)) b)) =
      evenBlocks b restore (List.replicate (half * 2) b ++ b :: sep :: output) := by
    rw [writtenFields_shape, evenBlocks_suffix, outputTag, tagLength]
    have suffix : (markedData ++ appendedFieldRuns fields) ++ List.replicate (4 * tagHalf) b =
        marks ++ output := by simp only [markedData, output, List.append_assoc]
    rw [suffix, markTail]
    simp only [restore, evenBlocks_join, evenBlocks, Nat.zero_mul, List.replicate_zero,
      List.nil_append, show 3 * tagHalf * 2 = 6 * tagHalf by omega]
  have transition : afterMoves printTime ⟨2, ⟨fieldLeft, sep :: markedData⟩⟩ =
      some ⟨4, ⟨left, evenBlocks b restore (List.replicate (half * 2) b ++ b :: sep :: output)⟩⟩ := by
    have start : fieldLeft = (fields.map (· * 2)).foldr fieldInput
        (List.replicate (3 * (tagHalf * 2)) g ++ sep :: left) := by simp only [fieldLeft, tagLength]
    rw [start, ← printedShape]
    exact printed
  have production : restoredLeft restore left = program := by
    simp only [restore, restoredLeft_join, restoredLeft, Nat.zero_mul, List.replicate_zero,
      List.nil_append, show 3 * tagHalf * 2 = 6 * tagHalf by omega]
    rw [restoredFields_shape, restored_dividers] <;> rfl
  have finish := restore_production_prefix restore half left output
  have pad : g :: g :: List.replicate (half * 2) g =
      List.replicate (2 * (spacers + index + 1)) g := by
    have lengthEq : 2 * (spacers + index + 1) = half * 2 + 2 := by dsimp only [half]; omega
    rw [lengthEq] <;> rfl
  have leftPad : g :: g :: (List.replicate (half * 2) g ++ restoredLeft restore left) =
      List.replicate (2 * (spacers + index + 1)) g ++ program := by
    rw [← List.cons_append, ← List.cons_append, pad, production]
  have path := afterMoves_add (afterMoves_add (afterMoves_add indexed scan') transition) finish
  rw [leftPad] at path
  exact ⟨_, path⟩

private theorem finRange_cut {n : Nat} (i : Fin n) :
    List.finRange n = (List.finRange n).take i.val ++ i :: (List.finRange n).drop (i.val + 1) := by
  have below : i.val < (List.finRange n).length := by simpa only [List.length_finRange] using i.isLt
  have cell : (List.finRange n)[i.val]'below = i :=
    (List.getElem_finRange below).trans (Fin.ext rfl)
  have drop := List.drop_eq_getElem_cons below
  rw [cell] at drop
  rw [← drop, List.take_append_drop]

private theorem action_bank_cut {q h : Nat} (p : Input q h) (e : Fin (h - 1)) (a : Fin q) :
    ∃ prior later : List (Production q h), prior.length = e.val * q + a.val ∧
      ((List.finRange (h - 1)).flatMap fun t => (List.finRange q).map (p.productions t)) =
        prior ++ p.productions e a :: later := by
  let priorTags := (List.finRange (h - 1)).take e.val
  let priorLetters := (List.finRange q).take a.val
  let earlier := priorTags.flatMap fun t => (List.finRange q).map (p.productions t)
  let later := ((List.finRange q).drop (a.val + 1)).map (p.productions e) ++
    ((List.finRange (h - 1)).drop (e.val + 1)).flatMap fun t => (List.finRange q).map (p.productions t)
  have total (tags : List (Fin (h - 1))) :
      (tags.flatMap fun t => (List.finRange q).map (p.productions t)).length = tags.length * q := by
    induction tags with
    | nil => simp
    | cons t tags ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
        List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  refine ⟨earlier ++ priorLetters.map (p.productions e), later, ?_, ?_⟩
  · simp only [earlier, priorTags, priorLetters, List.length_append, List.length_map,
      total, List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt a.isLt),
      Nat.min_eq_left (Nat.le_of_lt e.isLt)]
  · conv_lhs => rw [finRange_cut e]
    simp only [List.flatMap_append, List.flatMap_cons]
    have current : (List.finRange q).map (p.productions e) =
        priorLetters.map (p.productions e) ++ p.productions e a ::
          ((List.finRange q).drop (a.val + 1)).map (p.productions e) := by
      conv_lhs => rw [finRange_cut a]
      simp only [priorLetters, List.map_append, List.map_cons]
    rw [current]
    simp only [earlier, priorTags, later, List.append_assoc, List.cons_append]

private theorem skipped_actions {q h : Nat} (rules : List (Production q h)) :
    ∃ runs, runs.length = 8 * rules.length ∧
      rules.flatMap (fun rule => (actionRule rule).reverse ++ [sep]) = dividers [] (greenRows runs) := by
  induction rules with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons rule rest ih =>
    obtain ⟨tail, size, encoded⟩ := ih
    obtain ⟨first, firstEq⟩ := reverse_action_even rule
    have firstLength : first.length = 7 := by
      have counted := congrArg countDividers firstEq
      rw [even_dividers_count] at counted
      simp only [countDividers, List.countP_reverse, List.countP_nil] at counted
      change countDividers (actionRule rule) = first.length + 0 at counted
      rw [actionRule_dividers] at counted
      omega
    refine ⟨first ++ 0 :: tail, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, firstLength, size]
      omega
    · simp only [List.flatMap_cons, firstEq, encoded, List.append_assoc, List.singleton_append]
      rw [dividers_append_suffix]
      change dividers (dividers [] (greenRows (0 :: tail))) (greenRows first) = _
      rw [dividers_join]
      simp only [greenRows, List.map_append]

private theorem preceding_action_rows {q h : Nat} (prior later : List (Production q h))
    (chosen : Production q h) (far : List Complexity.Symbol) :
    ∃ tail, [sep].intercalate ((prior ++ chosen :: later).map fun r => (actionRule r).reverse) ++
        sep :: far = prior.flatMap (fun r => (actionRule r).reverse ++ [sep]) ++
      (actionRule chosen).reverse ++ sep :: tail := by
  induction prior with
  | nil =>
    cases later with
    | nil => exact ⟨far, by simp⟩
    | cons r rs =>
      exact ⟨[sep].intercalate ((r :: rs).map fun r => (actionRule r).reverse) ++ sep :: far,
        by simp only [List.nil_append, List.flatMap_nil, List.map_cons, List.intercalate_cons_cons,
          List.append_assoc, List.singleton_append, List.cons_append]⟩
  | cons r rs ih =>
    obtain ⟨tail, split⟩ := ih
    refine ⟨tail, ?_⟩
    change [sep].intercalate ((actionRule r).reverse ::
      (rs ++ chosen :: later).map (fun r => (actionRule r).reverse)) ++ sep :: far = _
    rw [List.intercalate_cons_of_ne_nil (by simp)]
    simp only [List.append_assoc]
    rw [split]
    simp only [List.flatMap_cons, List.append_assoc]

/-- Indexing a nonterminal tag together with the next letter selects the
actual production table entry. Each earlier production contributes eight
indexed dividers and consists of even runs. -/
theorem action_row_selection {q h : Nat} (p : Input q h) (e : Fin (h - 1)) (a : Fin q) :
    ∃ rows left, rows.length = 2 * (4 * (e.val * q + a.val + q) + 1) ∧
      (productionTape p).reverse = sep :: dividers
        ((actionRule (p.productions e a)).reverse ++ sep :: left) (greenRows rows) := by
  let as := (List.finRange q).reverse
  let letterRows := as.map aRule
  let letterSection := [sep, sep].intercalate letterRows ++ [sep, sep, sep]
  let eRows := (List.finRange (h - 1)).reverse.flatMap fun tag =>
    as.map fun a => actionRule (p.productions tag a)
  let forward := (List.finRange (h - 1)).flatMap fun tag => (List.finRange q).map (p.productions tag)
  let base := [Complexity.Symbol.blank, g, b, sep, sep]
  have reversed : eRows.reverse.map List.reverse = forward.map (fun rule => (actionRule rule).reverse) := by
    have per (tag : Fin (h - 1)) : (as.map fun a => actionRule (p.productions tag a)).reverse =
        (List.finRange q).map (fun a => actionRule (p.productions tag a)) := by
      rw [← List.map_reverse]
      simp only [as, List.reverse_reverse]
    simp only [eRows, forward, List.reverse_flatMap, List.reverse_reverse, Function.comp_def,
      per, List.map_flatMap, List.map_map]
  obtain ⟨prior, later, lengthPrior, split⟩ := action_bank_cut p e a
  change forward = _ at split
  have eNE : eRows ≠ [] := by
    intro no
    have impossible : [] = (forward.map fun rule => (actionRule rule).reverse) := by
      simpa only [no, List.reverse_nil, List.map_nil] using reversed
    rw [split] at impossible
    simp at impossible
  have full : (productionTape p).reverse = letterSection.reverse ++
      ([sep, sep] ++ [sep].intercalate (forward.map (fun rule => (actionRule rule).reverse))) ++
      letterSection.reverse ++ base.reverse := by
    change (base ++ letterSection ++
      (if eRows.isEmpty then [] else [sep].intercalate eRows ++ [sep, sep]) ++ letterSection).reverse = _
    simp only [List.isEmpty_eq_false_iff.mpr eNE, Bool.false_eq_true, if_false, List.reverse_append,
      intercalate_rev, reversed, List.append_assoc] <;> rfl
  have nearText : EvenDividerText ([sep, sep].intercalate (letterRows.reverse.map List.reverse)) := by
    refine EvenDividerText.intercalate _ _ ⟨[0, 0], rfl⟩ ?_
    intro row member
    obtain ⟨forward, occurs, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp occurs)
    exact reverse_letter_even i
  obtain ⟨nearRows, nearEq⟩ :=
    (show EvenDividerText [sep, sep] from ⟨[0, 0], rfl⟩).append nearText
  have near : letterSection.reverse = sep :: dividers [] (greenRows nearRows) := by
    rw [← nearEq]
    simp only [letterSection, List.reverse_append, intercalate_rev] <;> rfl
  have nearLength : nearRows.length = 8 * q := by
    have rowsCount : letterRows.length = q := by simp [letterRows, as]
    have rowsNE : letterRows ≠ [] := by
      intro empty
      rw [empty, List.length_nil] at rowsCount
      exact (Nat.ne_of_lt (Nat.zero_lt_of_lt a.isLt)) rowsCount
    have paper := nonempty_count letterRows [sep, sep] 6 rowsNE (by
      intro row member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact aRule_dividers i)
    rw [rowsCount, show countDividers [sep, sep] = 2 by rfl] at paper
    have counted := congrArg countDividers near
    have head (tail : List Complexity.Symbol) : countDividers (sep :: tail) =
        countDividers tail + 1 := List.countP_cons_of_pos rfl
    rw [head, even_dividers_count] at counted
    simp only [letterSection, countDividers, List.countP_reverse, List.countP_append] at counted
    change countDividers ([sep, sep].intercalate letterRows) + 3 = nearRows.length + 0 + 1 at counted
    omega
  obtain ⟨skipped, skippedLength, skippedEq⟩ := skipped_actions prior
  obtain ⟨left, chosen⟩ := preceding_action_rows prior later (p.productions e a)
    (dividers [] (greenRows nearRows) ++ base.reverse)
  refine ⟨nearRows ++ [0, 0] ++ skipped, left, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, nearLength, skippedLength,
      lengthPrior]
    omega
  · rw [full, split, near]
    simp only [List.append_assoc, List.cons_append]
    rw [chosen, skippedEq]
    have attach (rows : List Nat) (tail : List Complexity.Symbol) :
        dividers [] (greenRows rows) ++ tail = dividers tail (greenRows rows) :=
      dividers_append_suffix _ _
    have layout : sep :: (dividers [] (greenRows nearRows) ++
        (dividers [] (greenRows [0, 0]) ++
          (dividers [] (greenRows skipped) ++ ((actionRule (p.productions e a)).reverse ++ sep :: left)))) =
        sep :: dividers ((actionRule (p.productions e a)).reverse ++ sep :: left)
          (greenRows (nearRows ++ [0, 0] ++ skipped)) := by
      rw [attach skipped, attach [0, 0], attach nearRows, dividers_join, dividers_join]
      simp only [greenRows, List.map_append, List.append_assoc]
    have dividersZero : dividers [] (greenRows [0, 0]) = [sep, sep] := rfl
    simpa only [dividersZero, List.cons_append, List.append_assoc, List.nil_append] using layout

private def emittedTag {q h : Nat} : Production q h → Fin h
  | .one _ tag => tag
  | .two _ _ tag => tag

private def emittedBlocks {q h : Nat} : Production q h → List (Fin q × Bool)
  | .one a _ => [(a, false)]
  | .two a second _ => [(a, false), (second, true)]

private def actionLetterFields {q h : Nat} : Production q h → List Nat
  | .one a _ => [2 * a.val]
  | .two a second _ => [2 * a.val, 2 * (h * q) + 2 * second.val + 1]

private def actionTagFields {q h : Nat} (tag : Fin h) : List Nat :=
  if tag.val + 1 = h then [2 * (q * (h + 1)) + 1] else []

private def actionFields {q h : Nat} (rule : Production q h) : List Nat :=
  actionLetterFields rule ++ actionTagFields (q := q) (emittedTag rule)

private def actionTagHalf {q h : Nat} (tag : Fin h) : Nat :=
  if tag.val + 1 = h then 0 else 2 * (q * (tag.val + 1))

private theorem action_field_spans {q h : Nat} (rule : Production q h)
    (left : List Complexity.Symbol) :
    ∃ tail, (actionRule rule).reverse ++ sep :: left = sep ::
      ((actionFields rule).map (· * 2)).foldr fieldInput
        (List.replicate (6 * actionTagHalf (q := q) (emittedTag rule)) g ++ sep :: tail) := by
  have spanA (n : Nat) : 3 * ((2 * n) * 2) + 2 = 12 * n + 2 := by omega
  have spanAExtra (n : Nat) : 3 * ((2 * (h * q) + 2 * n + 1) * 2) + 2 =
      12 * h * q + 12 * n + 8 := by
    rw [Nat.mul_assoc 12 h q]
    omega
  have spanTag (tag : Fin h) : 6 * (2 * (q * (tag.val + 1))) = 12 * q * (tag.val + 1) := by
    rw [Nat.mul_assoc 12 q (tag.val + 1)]
    omega
  have terminal (tag : Fin h) (last : tag.val + 1 = h) :
      3 * ((2 * (q * (h + 1)) + 1) * 2) + 2 = 12 * q + 8 + 12 * q * (tag.val + 1) := by
    rw [last, Nat.mul_add q h 1, Nat.mul_one, Nat.mul_assoc 12 q h]
    omega
  cases rule with
  | one first tag =>
    by_cases last : tag.val + 1 = h
    · refine ⟨sep :: sep :: left, ?_⟩
      simp only [actionRule, actionFields, actionLetterFields, actionTagFields, actionTagHalf,
        emittedTag, last, if_true, List.reverse_append, List.reverse_replicate, List.reverse_cons,
        List.reverse_nil, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        List.append_assoc, List.cons_append, List.singleton_append, List.nil_append,
        fieldInput, spanA, terminal tag last, Nat.mul_zero, List.replicate_zero] <;> rfl
    · refine ⟨sep :: sep :: sep :: sep :: left, ?_⟩
      simp only [actionRule, actionFields, actionLetterFields, actionTagFields, actionTagHalf,
        emittedTag, last, if_false, List.reverse_append, List.reverse_replicate, List.reverse_cons,
        List.reverse_nil, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        List.append_assoc, List.cons_append, List.singleton_append, List.nil_append,
        fieldInput, spanA, spanTag, Nat.zero_add] <;> rfl
  | two first second tag =>
    by_cases last : tag.val + 1 = h
    · refine ⟨left, ?_⟩
      simp only [actionRule, actionFields, actionLetterFields, actionTagFields, actionTagHalf,
        emittedTag, last, if_true, List.reverse_append, List.reverse_replicate, List.reverse_cons,
        List.reverse_nil, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        List.append_assoc, List.cons_append, List.singleton_append, List.nil_append,
        fieldInput, spanA, spanAExtra, terminal tag last, Nat.mul_zero, List.replicate_zero] <;> rfl
    · refine ⟨sep :: sep :: left, ?_⟩
      simp only [actionRule, actionFields, actionLetterFields, actionTagFields, actionTagHalf,
        emittedTag, last, if_false, List.reverse_append, List.reverse_replicate, List.reverse_cons,
        List.reverse_nil, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        List.append_assoc, List.cons_append, List.singleton_append, List.nil_append,
        fieldInput, spanA, spanAExtra, spanTag, Nat.zero_add] <;> rfl

private theorem one_zero_prefix (n : Nat) : b :: List.replicate n b = List.replicate (1 + n) b := by
  rw [Nat.add_comm]
  rfl

private theorem one_zero_suffix (n : Nat) : List.replicate n b ++ [b] = List.replicate (1 + n) b := by
  change List.replicate n b ++ List.replicate 1 b = _
  rw [List.replicate_append_replicate, Nat.add_comm]

private theorem action_output_shape {q h : Nat} (rule : Production q h) (data : List Complexity.Symbol) :
    data ++ [b, b, b] ++ appendedFieldRuns (actionFields rule) ++
        List.replicate (4 * actionTagHalf (q := q) (emittedTag rule)) b =
      data ++ (emittedBlocks rule).flatMap (beforeBlock h) ++ eData q (emittedTag rule) ++ [b] := by
  have mergeA (n : Nat) : [b, b, b] ++ List.replicate (4 * (2 * n)) b =
      List.replicate (8 * n + 3) b := by
    change List.replicate 3 b ++ List.replicate (4 * (2 * n)) b = _
    rw [List.replicate_append_replicate]
    congr 1
    omega
  have mergeExtra (n : Nat) : b :: List.replicate (4 * (2 * (h * q) + 2 * n + 1)) b =
      List.replicate (8 * h * q + 8 * n + 5) b := by
    rw [one_zero_prefix, Nat.mul_assoc 8 h q]
    congr 1
    omega
  have mergeTerminal : b :: List.replicate (4 * (2 * (q * (h + 1)) + 1)) b =
      List.replicate (8 * q * (h + 1) + 5) b := by
    rw [one_zero_prefix, Nat.mul_assoc 8 q (h + 1)]
    congr 1
    omega
  have unbroken (tag : Fin h) : b :: List.replicate (4 * (2 * (q * (tag.val + 1)))) b =
      List.replicate (8 * q * (tag.val + 1)) b ++ [b] := by
    rw [one_zero_prefix, one_zero_suffix, Nat.mul_assoc 8 q (tag.val + 1)]
    congr 1
    omega
  have ordinary (a : Fin q) (rest : List Complexity.Symbol) :
      [b, b, b] ++ (List.replicate (4 * (2 * a.val)) b ++ ([sep, b] ++ rest)) =
        aData a ++ b :: rest := by
    rw [← List.append_assoc [b, b, b], mergeA]
    simp only [aData, List.append_assoc, List.cons_append, List.nil_append]
  have extended (a : Fin q) (rest : List Complexity.Symbol) :
      b :: (List.replicate (4 * (2 * (h * q) + 2 * a.val + 1)) b ++ ([sep, b] ++ rest)) =
        beforeBlock h (a, true) ++ b :: rest := by
    rw [← List.cons_append, mergeExtra]
    simp only [beforeBlock, if_true, List.append_assoc, List.cons_append, List.nil_append]
  have finalBlock (tag : Fin h) (last : tag.val + 1 = h) :
      b :: (List.replicate (4 * (2 * (q * (h + 1)) + 1)) b ++ [sep, b]) = eData q tag ++ [b] := by
    rw [← List.cons_append, mergeTerminal]
    simp only [eData, if_pos last, List.append_assoc, List.singleton_append]
  have otherTag (tag : Fin h) (notLast : ¬tag.val + 1 = h) :
      b :: List.replicate (4 * (2 * (q * (tag.val + 1)))) b = eData q tag ++ [b] := by
    simpa only [eData, if_neg notLast] using unbroken tag
  have tagShape (tag : Fin h) :
      b :: (appendedFieldRuns (actionTagFields (q := q) tag) ++
        List.replicate (4 * actionTagHalf (q := q) tag) b) = eData q tag ++ [b] := by
    by_cases last : tag.val + 1 = h
    · simpa only [actionTagFields, actionTagHalf, if_pos last, appendedFieldRuns,
        List.flatMap_singleton, Nat.mul_zero, List.replicate_zero, List.append_nil]
        using finalBlock tag last
    · simpa only [actionTagFields, actionTagHalf, if_neg last, appendedFieldRuns,
        List.flatMap_nil, List.nil_append] using otherTag tag last
  have fieldCons (n : Nat) (rest : List Nat) :
      appendedFieldRuns (n :: rest) =
        (List.replicate (4 * n) b ++ [sep, b]) ++ appendedFieldRuns rest := by
    simp only [appendedFieldRuns, List.flatMap_cons]
  have ordinaryBlock (a : Fin q) : beforeBlock h (a, false) = aData a := rfl
  cases rule with
  | one first tag =>
    change data ++ [b, b, b] ++ appendedFieldRuns (2 * first.val :: actionTagFields (q := q) tag) ++
        List.replicate (4 * actionTagHalf (q := q) tag) b = _
    rw [fieldCons]
    simp only [emittedBlocks, emittedTag, List.flatMap_singleton, ordinaryBlock, List.append_assoc]
    rw [ordinary, tagShape] <;> simp only [List.append_assoc]
  | two first second tag =>
    change data ++ [b, b, b] ++ appendedFieldRuns
        (2 * first.val :: (2 * (h * q) + 2 * second.val + 1) :: actionTagFields (q := q) tag) ++
        List.replicate (4 * actionTagHalf (q := q) tag) b = _
    rw [fieldCons, fieldCons]
    simp only [emittedBlocks, emittedTag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ordinaryBlock, List.append_assoc]
    rw [ordinary, extended, tagShape] <;> simp only [List.append_assoc]

/-- A leading nonterminal tag consumes the next letter and selects the
actual row of the source table. The fixed machine appends the row's one or
two letters and its tag, with the special second-letter form when needed.
The successor is synchronized, and all intervening ticks are continuing. -/
theorem nonterminal_tag_step {q h : Nat} (p : Input q h) (c : Configuration)
    (e : Fin (h - 1)) (a : Fin q) (tail : List (Fin q))
    (atHead : p.beforeTag = []) (tagIndex : p.tag.val = e.val) (letters : p.afterTag = a :: tail)
    (sync : Synchronized p c) :
    let next := match p.productions e a with
      | .one first tag =>
        { p with
          beforeTag := tail ++ [first]
          tag := tag
          afterTag := []
          hasLetter := Or.inl (by simp) }
      | .two first second tag =>
        { p with
          beforeTag := tail ++ [first, second]
          tag := tag
          afterTag := []
          hasLetter := Or.inl (by simp) }
    ∃ fuel after, 0 < fuel ∧ afterMoves fuel c = some after ∧ Synchronized next after ∧
      ∀ n, n ≤ fuel → Complexity.run biTagReference n c = none := by
  intro next
  obtain ⟨before, spacers, noLetters, entry⟩ := sync
  have noneBefore : before = [] := by
    rw [atHead] at noLetters
    cases before with
    | nil => rfl
    | cons head rest => simp at noLetters
  subst before
  let rule := p.productions e a
  let index := 4 * (e.val * q + a.val + q) + 1
  let data := tail.flatMap aData
  let pending := tail.map (fun a => (a, false)) ++ emittedBlocks rule
  let afterSpacers := spacers + index + 1
  have ordinary (xs : List (Fin q)) :
      (xs.map (fun a => (a, false))).flatMap (beforeBlock h) = xs.flatMap aData := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [beforeBlock, ih]
  have decodedBefore : pending.map Prod.fst = next.beforeTag := by
    cases law : p.productions e a <;>
      simp [next, pending, rule, law, emittedBlocks, Function.comp_def]
  have decodedTag : emittedTag rule = next.tag := by
    cases law : p.productions e a <;> simp [next, rule, law, emittedTag]
  have emptyRight : next.afterTag = [] := by
    cases law : p.productions e a <;> simp [next, law]
  have sameProgram : productionTape next = productionTape p := by
    cases law : p.productions e a <;> simp [next, law, productionTape]
  obtain ⟨rows, left, count, selected⟩ := action_row_selection p e a
  obtain ⟨earlier, fieldLayout⟩ := action_field_spans rule left
  change (productionTape p).reverse = sep :: dividers ((actionRule rule).reverse ++ sep :: left)
    (greenRows rows) at selected
  rw [fieldLayout] at selected
  obtain ⟨ticks, moved⟩ := selected_action_unbroken_tag (actionFields rule) rows
    (actionTagHalf (q := q) (emittedTag rule)) index spacers earlier data count
    (by
      intro s hs
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hs
      have one : soundEdge (aData x) := by
        exact soundEdge_append _ _ (soundEdge_zeros _)
          (soundEdge_cons _ _ (Or.inr rfl) (fun _ h => nomatch h))
      exact one s hx)
  have nonterminal : ¬p.tag.val + 1 = h := by have below := e.isLt; omega
  have readCount : 8 * q * (p.tag.val + 1) + (8 * a.val + 3) = 2 * index + 1 := by
    rw [tagIndex, Nat.mul_assoc 8 q, Nat.mul_add q, Nat.mul_one, Nat.mul_comm q e.val,
      Nat.mul_add 8]
    simp only [index]
    omega
  have start : (synchronizedConfig p [] spacers).tape.right =
      List.replicate (2 * index + 1) b ++ sep :: (data ++ [b]) := by
    simp only [synchronizedConfig, List.flatMap_nil, List.nil_append, eData, nonterminal, if_false,
      letters, List.flatMap_cons, aData, List.append_assoc, List.singleton_append, data]
    rw [← List.append_assoc, List.replicate_append_replicate, readCount] <;> rfl
  have endTape : (synchronizedConfig next pending afterSpacers).tape.right =
      data ++ [b, b, b] ++ appendedFieldRuns (actionFields rule) ++
        List.replicate (4 * actionTagHalf (q := q) (emittedTag rule)) b := by
    rw [action_output_shape]
    simp only [synchronizedConfig, pending, List.flatMap_append, ordinary, emptyRight,
      List.flatMap_nil, List.nil_append, data, decodedTag, List.append_assoc]
  have startConfig : synchronizedConfig p [] spacers =
      ⟨0, ⟨List.replicate (2 * spacers) g ++ (productionTape p).reverse,
        List.replicate (2 * index + 1) b ++ sep :: (data ++ [b])⟩⟩ := by
    change (⟨0, ⟨(synchronizedConfig p [] spacers).tape.left,
      (synchronizedConfig p [] spacers).tape.right⟩⟩ : Configuration) = _
    rw [start]
    simp only [synchronizedConfig, List.reverse_append, List.reverse_replicate] <;> rfl
  have endConfig : synchronizedConfig next pending afterSpacers =
      ⟨0, ⟨List.replicate (2 * afterSpacers) g ++ (productionTape p).reverse,
        data ++ [b, b, b] ++ appendedFieldRuns (actionFields rule) ++
          List.replicate (4 * actionTagHalf (q := q) (emittedTag rule)) b⟩⟩ := by
    change (⟨0, ⟨(synchronizedConfig next pending afterSpacers).tape.left,
      (synchronizedConfig next pending afterSpacers).tape.right⟩⟩ : Configuration) = _
    rw [endTape]
    simp only [synchronizedConfig, sameProgram, List.reverse_append, List.reverse_replicate] <;> rfl
  have exactPath : afterMoves ticks (synchronizedConfig p [] spacers) =
      some (synchronizedConfig next pending afterSpacers) := by
    rw [startConfig, endConfig, selected]
    exact moved
  have positive : 0 < ticks := by
    by_contra no
    have zero : ticks = 0 := by omega
    rw [zero, afterMoves] at exactPath
    have lengthEq := congrArg (fun cfg : Configuration => cfg.tape.left.length) (Option.some.inj exactPath)
    rw [startConfig, endConfig] at lengthEq
    simp only [Complexity.Config.tape, Complexity.Tape.left, List.length_append,
      List.length_replicate, afterSpacers] at lengthEq
    omega
  obtain ⟨after, ran, related⟩ := afterMoves_equivalent ⟨entry.1.symm, entry.2.symm⟩ exactPath
  exact ⟨ticks, after, positive, ran, ⟨pending, afterSpacers, decodedBefore,
    ⟨related.1.symm, related.2.symm⟩⟩, fun n hn => run_none_before ran hn⟩

/-- A nonempty synchronized prefix rotates its first source letter. Either
physical encoding is accepted, and no earlier tick halts. -/
theorem synchronized_rotation {q h : Nat} (p : Input q h) (c : Configuration)
    (a : Fin q) (tail : List (Fin q)) (tags : 2 ≤ h) (before : p.beforeTag = a :: tail)
    (sync : Synchronized p c) :
    let next := { p with
      beforeTag := tail
      afterTag := p.afterTag ++ [a]
      hasLetter := Or.inr (by simp) }
    ∃ fuel after, 0 < fuel ∧ afterMoves fuel c = some after ∧ Synchronized next after ∧
      ∀ n, n ≤ fuel → Complexity.run biTagReference n c = none := by
  intro next
  have present : p.beforeTag ≠ [] := by simp [before]
  obtain ⟨head, extended, rest, spacers, decodePrefix, shape⟩ := synchronized_nonempty p c sync present
  rw [before] at decodePrefix
  obtain ⟨first, others⟩ := List.cons.inj decodePrefix
  subst head
  cases extended with
  | false => simpa only [← others, next] using ordinary_letter_step p c a rest spacers shape
  | true => simpa only [← others, next] using extended_letter_step p c a rest spacers tags shape

end D5.S0.Computability.WordNetwork.BiTagPhases
