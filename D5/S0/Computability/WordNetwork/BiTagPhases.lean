/- GID: D5/S0/Computability/WordNetwork/BiTagPhases
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagPhases
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Execute the selected nonterminal production and restore synchronization. -/

import D5.S0.Computability.WordNetwork.BiTagPhaseRotation
import D5.S0.Computability.WordNetwork.BiTagPhaseTerminal

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.BiTagPhases

open BiTagInput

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
private theorem print_separated_fields (fields : List Nat) (data left : List Complexity.Symbol)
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
private theorem print_nonterminal_fields (fields : List Nat) (tagTriples : Nat)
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
private theorem selected_action_unbroken_tag (fields rows : List Nat) (tagHalf index spacers : Nat)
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
private theorem action_row_selection {q h : Nat} (p : Input q h) (e : Fin (h - 1)) (a : Fin q) :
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


end D5.S0.Computability.WordNetwork.BiTagPhases
