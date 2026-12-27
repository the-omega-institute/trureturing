/- GID: D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagPhaseIndexPrint
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Index, restore and print with the literal six-state machine. -/

import D5.S0.Computability.WordNetwork.BiTagPhasePrimitives

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.BiTagPhases

open BiTagInput

/-- In u1, the leftward indexing pass changes the consecutive green
symbols to binary zero and stops scanning the next boundary cell. -/
private theorem index_left (n : Nat) (boundary : Complexity.Symbol)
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
private theorem index_right (n : Nat) (left right : List Complexity.Symbol) :
    afterMoves n ⟨1, ⟨left, List.replicate n b ++ right⟩⟩ =
      some ⟨1, ⟨List.replicate n g ++ left, right⟩⟩ := by
  induction n generalizing left with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (a := b), List.replicate_succ' (a := g), List.append_assoc]
    exact ih (g :: left)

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
private theorem index_next_divider (used left right : List Complexity.Symbol)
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

def dividers (left : List Complexity.Symbol) :
    List (List Complexity.Symbol) → List Complexity.Symbol
  | [] => left
  | block :: blocks => block ++ sep :: dividers left blocks

private def extendUsed (used block : List Complexity.Symbol) : List Complexity.Symbol :=
  g :: (used ++ .blank :: block)

def covered (used : List Complexity.Symbol) :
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
private theorem restore_pairs (n : Nat) (left right : List Complexity.Symbol) :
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
private theorem restore_delimiter (n : Nat) (left right : List Complexity.Symbol) :
    afterMoves (n * 2 + 2) ⟨4, ⟨left, List.replicate (n * 2) b ++ b :: sep :: right⟩⟩ =
      some ⟨0, ⟨g :: g :: (List.replicate (n * 2) g ++ left), right⟩⟩ := by
  have tail : afterMoves 2 ⟨4, ⟨List.replicate (n * 2) g ++ left, b :: sep :: right⟩⟩ =
      some ⟨0, ⟨g :: g :: (List.replicate (n * 2) g ++ left), right⟩⟩ := rfl
  exact afterMoves_add (restore_pairs n left (b :: sep :: right)) tail

def evenBlocks (bit : Complexity.Symbol) (ns : List Nat)
    (right : List Complexity.Symbol) : List Complexity.Symbol :=
  match ns with
  | [] => right
  | n :: rest => List.replicate (n * 2) bit ++ sep :: evenBlocks bit rest right

def restoredLeft (ns : List Nat) (left : List Complexity.Symbol) :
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

def printLeftLetter : Complexity.Symbol → Complexity.Symbol
  | .blank => sep
  | _ => b

/-- The u3 leftward pass restores temporarily blank delimiters and marks
the green bits. Its next instruction observes the first boundary cell. -/
private theorem print_left_prefix (symbols left : List Complexity.Symbol) (boundary : Complexity.Symbol)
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
private theorem halt_after_print_prefix (symbols left right : List Complexity.Symbol)
    (scannable : ∀ a ∈ symbols, a = g ∨ a = .blank) :
    Complexity.run biTagReference (symbols.length + 3)
        (printLeftStart symbols (g :: .blank :: left) b right) =
      some (true, ⟨left, .blank :: b :: b :: (symbols.reverse.map printLeftLetter ++ right)⟩) := by
  rw [run_after_moves 3 (print_left_prefix symbols (g :: .blank :: left) b right scannable)]
  rfl

def countDividers (xs : List Complexity.Symbol) : Nat :=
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

theorem aRule_dividers {q : Nat} (a : Fin q) : countDividers (aRule a) = 6 := by
  simp [aRule, countDividers, List.countP_replicate]

theorem actionRule_dividers {q h : Nat} (prod : Production q h) :
    countDividers (actionRule prod) = 7 := by
  cases prod <;> simp [actionRule, countDividers, List.countP_replicate]

theorem nonempty_count (rows : List (List Complexity.Symbol)) (gap : List Complexity.Symbol)
    (n : Nat) (nonempty : rows ≠ []) (each : ∀ row ∈ rows, countDividers row = n) :
    countDividers (gap.intercalate rows) + countDividers gap =
      rows.length * (n + countDividers gap) := by
  cases rows with
  | nil => exact (nonempty rfl).elim
  | cons first rest => exact countedIntercalate gap first rest n each

def soundEdge (symbols : List Complexity.Symbol) : Prop :=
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
private theorem right_scan_writes_separator (symbols left : List Complexity.Symbol)
    (valid : soundEdge symbols) :
    afterMoves (symbols.length + 3) (atPrintRight left (symbols ++ [.blank]) true) =
      some (match scanRightLeft left symbols with
        | [] => ⟨2, ⟨[], [.blank, sep, b]⟩⟩
        | found :: earlier => ⟨2, ⟨earlier, [found, sep, b]⟩⟩) :=
  right_writes_separator symbols left [.blank] valid (Or.inr rfl)

/-- The leftward scan uses the same four-instruction path at either a zero
or a separator when the preceding two cells are green. The third cell
selects the scanner that will append two zeros or a separator and a zero. -/
private theorem print_marker_select (left right : List Complexity.Symbol)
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

theorem soundEdge_append (a z : List Complexity.Symbol)
    (ha : soundEdge a) (hz : soundEdge z) : soundEdge (a ++ z) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hz x h

theorem soundEdge_cons (a : Complexity.Symbol) (tail : List Complexity.Symbol)
    (h : a = b ∨ a = sep) (valid : soundEdge tail) : soundEdge (a :: tail) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact valid x hx

theorem soundEdge_zeros (n : Nat) : soundEdge (List.replicate n b) :=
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

theorem print_zero_pairs (n : Nat) (data left : List Complexity.Symbol)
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

theorem print_separated_run (n : Nat) (data left : List Complexity.Symbol)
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

theorem begin_selected_print (marks left data : List Complexity.Symbol)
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

theorem soundEdge_printed_marks (marks : List Complexity.Symbol) :
    soundEdge (marks.map printLeftLetter) := by
  intro x h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
  cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- A terminal printing pass traverses the suffix and then the marked
production cells. The halt keeps the complete restored region. -/
private theorem terminal_print_through_marks (symbols marks left ending : List Complexity.Symbol)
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

def isGreen (xs : List Complexity.Symbol) : Prop := ∀ a ∈ xs, a = g

theorem dividers_count_add (xs ys : List Complexity.Symbol) :
    countDividers (xs ++ ys) = countDividers xs + countDividers ys := by
  exact List.countP_append

theorem green_count (word : List Complexity.Symbol) (all : isGreen word) :
    countDividers word = 0 := by
  apply List.countP_eq_zero.mpr
  intro a ha
  rw [all a ha]
  decide

theorem dividers_count (blocks : List (List Complexity.Symbol)) (left : List Complexity.Symbol)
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

theorem covered_scannable (used : List Complexity.Symbol)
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

theorem covered_layout (used : List Complexity.Symbol)
    (blocks : List (List Complexity.Symbol)) :
    covered used blocks = List.replicate (blocks.length + 1) g ++ used ++
      (blocks.flatMap (fun block => .blank :: block) ++ [.blank]) := by
  induction blocks generalizing used with
  | nil => simp [covered, extendUsed]
  | cons block blocks ih =>
    simp only [covered, ih, extendUsed, List.length_cons, List.flatMap_cons]
    rw [List.replicate_succ' (n := blocks.length + 1)]
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

def greenRows (rows : List Nat) : List (List Complexity.Symbol) :=
  rows.map fun n => List.replicate (n * 2) g

theorem evenBlocks_join (bit : Complexity.Symbol) (xs ys : List Nat)
    (tail : List Complexity.Symbol) :
    evenBlocks bit (xs ++ ys) tail = evenBlocks bit xs (evenBlocks bit ys tail) := by
  induction xs with
  | nil => rfl
  | cons n xs ih => simp only [List.cons_append, evenBlocks, ih]

theorem restoredLeft_join (xs ys : List Nat) (left : List Complexity.Symbol) :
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

theorem indexedMarks (rows : List Nat) (spacers : Nat)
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

theorem restored_dividers (rows : List Nat) (left : List Complexity.Symbol) :
    restoredLeft rows.reverse (sep :: left) = sep :: dividers left (greenRows rows) := by
  induction rows with
  | nil => rfl
  | cons n rows ih =>
    rw [List.reverse_cons, restoredLeft_join, ih] <;> rfl

theorem halt_from_dividers (used : List Complexity.Symbol)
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


end D5.S0.Computability.WordNetwork.BiTagPhases
