/- GID: D5/S0/Computability/WordNetwork/BiTagPhaseTerminal
   generality: I
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagPhaseTerminal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Execute the terminal tag and preserve the full halting tape. -/

import D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.BiTagPhases

open BiTagInput

/-- With a nonempty nonterminal block, the actual initial left tape has
exactly as many production dividers as the terminal data run has zero bits.
The result counts the two letter sections, the action section, and all
inter-section dividers in the actual loader. -/
private theorem load_terminal_divider_count {q h : Nat} (p : Input q h)
    (tags : 2 ≤ h) :
    countDividers (load p).tape.left = 8 * q * (h + 1) + 5 := by
  have nonempty : p.beforeTag ++ p.afterTag ≠ [] := by
    intro empty
    obtain ⟨before, after⟩ := List.append_eq_nil_iff.mp empty
    exact p.hasLetter.elim (fun h => h before) (fun h => h after)
  obtain ⟨letter, _, _⟩ := List.exists_cons_of_ne_nil nonempty
  have letters : 0 < q := Nat.zero_lt_of_lt letter.isLt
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

/-- Three consecutive dividers after the spacer give the two separators
immediately before the final marker. The positive marker length includes
every indexed divider and all spacer cells. -/
private theorem terminal_frame_for_spacer (spacers : Nat) (blocks : List (List Complexity.Symbol))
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
    (hx : isIndexText xs) (hy : isIndexText ys) : isIndexText (xs ++ ys) :=
  List.forall_mem_append.mpr ⟨hx, hy⟩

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
  have plain : soundEdge (letters.flatMap aData) :=
    List.forall_mem_flatMap.mpr fun _ _ =>
      soundEdge_append _ _ (soundEdge_zeros _)
        (soundEdge_cons _ _ (Or.inr rfl) (fun _ h => nomatch h))
  exact soundEdge_append _ _ plain (soundEdge_zeros 1)

/-- For the admitted loader domain, a terminal E at the head gives a real
halt of the fixed six-state program. The original suffix and the final two
written zeros survive on the right. -/
private theorem loaded_terminal_halts {q h : Nat} (p : Input q h)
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
    have count := load_terminal_divider_count p tags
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
    (tags : 2 ≤ h) (atHead : p.beforeTag = [])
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
  obtain ⟨fuel, earlier, exactHalt⟩ := loaded_terminal_halts canon tags atHead terminal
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


end D5.S0.Computability.WordNetwork.BiTagPhases
