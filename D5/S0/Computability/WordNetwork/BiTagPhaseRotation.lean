/- GID: D5/S0/Computability/WordNetwork/BiTagPhaseRotation
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagPhaseRotation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rotate ordinary and extended letters through the corresponding production rows. -/

import D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
import D5.S0.Computability.WordNetwork.TerminalOnlyObstruction
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.BiTagPhases

open BiTagInput
open TerminalOnlyObstruction (afterMoves)

private theorem synchronized_nonempty {q h : Nat} (p : Input q h) (c : Configuration)
    (sync : Synchronized p c) (present : p.beforeTag ≠ []) :
    ∃ a extended rest spacers, p.beforeTag = a :: rest.map Prod.fst ∧
      ConfigEquivalent c (synchronizedConfig p ((a, extended) :: rest) spacers) := by
  obtain ⟨encoded, spacers, decodePrefix, shape⟩ := sync
  cases encoded with
  | nil => exact (present decodePrefix.symm).elim
  | cons item rest =>
    exact ⟨item.1, item.2, rest, spacers, decodePrefix.symm, by simpa using shape⟩

/-- The selected ordinary-letter row yields its exact new letter block.
The head stops at the preceding green-run separator, before restoration
of the production text and the old data delimiter. -/
private theorem print_letter_row {q : Nat} (a : Fin q) (data left : List Complexity.Symbol)
    (valid : soundEdge data) :
    ∃ fuel, afterMoves fuel
        ⟨2, ⟨List.replicate (12 * a.val + 2) g ++ sep :: sep :: left, sep :: data⟩⟩ =
      some ⟨2, ⟨left, sep :: sep :: b :: b :: (List.replicate (12 * a.val) b ++
        sep :: (data ++ List.replicate (8 * a.val) b ++ [sep, b]))⟩⟩ := by
  simpa only [
    show 3 * (4 * a.val) = 12 * a.val by omega,
    show 2 * (4 * a.val) = 8 * a.val by omega] using print_separated_run (4 * a.val) data left valid

/-- Given the divider decomposition that selects a letter row, the
actual transitions reach the restoration state with the appended
letter and the untouched old data suffix. -/
private theorem indexed_letter_begins_restore {q : Nat} (a : Fin q)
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

/-- Index an odd-length letter representation to a row whose intervening
green runs are all even. Printing appends the ordinary encoding, and
restoration recovers the full production text and an even spacer. -/
private theorem rotate_selected_letter {q : Nat} (a : Fin q) (index spacers : Nat)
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

theorem intercalate_rev (gap : List Complexity.Symbol)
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

theorem dividers_join (xs ys : List (List Complexity.Symbol)) (left : List Complexity.Symbol) :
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
private theorem ordinary_letter_selection {q h : Nat} (p : Input q h) (a : Fin q) :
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
  have suffix : soundEdge (p.afterTag.flatMap aData) :=
    List.forall_mem_flatMap.mpr fun _ _ =>
      soundEdge_append _ _ (soundEdge_zeros _)
        (soundEdge_cons _ _ (Or.inr rfl) (fun _ h => nomatch h))
  exact soundEdge_append _ _ (soundEdge_append _ _ (any_before_blocks before) tag) suffix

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
  obtain ⟨after, ran, good⟩ :=
    afterMoves_equivalent (Complexity.Status.Equivalent.symm entry) exactStart
  exact ⟨ticks, after, positive, ran, ⟨before, _, rfl, Complexity.Status.Equivalent.symm good⟩,
    fun n hn => run_none_before ran hn⟩

/-- An ordinary leading letter rotates to the end and the machine returns
to a synchronized configuration without an earlier halt. -/
private theorem ordinary_letter_step {q h : Nat} (p : Input q h) (c : Configuration)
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

def EvenDividerText (text : List Complexity.Symbol) : Prop :=
  ∃ runs, text = dividers [] (greenRows runs)

theorem dividers_append_suffix (rows : List (List Complexity.Symbol))
    (suffix : List Complexity.Symbol) : dividers [] rows ++ suffix = dividers suffix rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp only [dividers, List.append_assoc, List.cons_append, ih]

theorem EvenDividerText.append {first second : List Complexity.Symbol}
    (hfirst : EvenDividerText first) (hsecond : EvenDividerText second) :
    EvenDividerText (first ++ second) := by
  obtain ⟨a, rfl⟩ := hfirst
  obtain ⟨z, rfl⟩ := hsecond
  refine ⟨a ++ z, ?_⟩
  rw [dividers_append_suffix, dividers_join]
  simp only [greenRows, List.map_append]

theorem EvenDividerText.intercalate (gap : List Complexity.Symbol)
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

theorem reverse_action_even {q h : Nat} (rule : Production q h) :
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

theorem reverse_letter_even {q : Nat} (a : Fin q) :
    EvenDividerText (aRule a).reverse := by
  refine ⟨[0, 6 * a.val + 1, 0, 0, 0, 0], ?_⟩
  have span : (6 * a.val + 1) * 2 = 12 * a.val + 2 := by omega
  simp only [aRule, greenRows, dividers, List.map_cons, List.map_nil, List.reverse_append,
    List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_assoc, span, Nat.zero_mul, List.replicate_zero,
    List.append_nil] <;> rfl

theorem even_dividers_count (rows : List Nat) (suffix : List Complexity.Symbol) :
    countDividers (dividers suffix (greenRows rows)) = rows.length + countDividers suffix := by
  have green (block : List Complexity.Symbol) (member : block ∈ greenRows rows) : isGreen block := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    exact fun _ h => List.eq_of_mem_replicate h
  simpa only [greenRows, List.length_map] using dividers_count _ suffix green

/-- An extended leading letter indexes its copy in the far letter section.
All runs passed on the way have even length, so the same restoration
lemma applies as for an ordinary leading letter. -/
private theorem extended_letter_selection {q h : Nat} (p : Input q h) (a : Fin q) (tags : 2 ≤ h) :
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
private theorem extended_letter_step {q h : Nat} (p : Input q h) (c : Configuration)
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
