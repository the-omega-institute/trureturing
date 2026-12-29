/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryPositionGrammar
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherBinaryPositionGrammar
   mirror-E: none(waiver:binary-position-grammar)
   anchors: [mathlib/module/Mathlib.Data.List.OfFn]
   utility: none
   digest: Exact positional binary grammars for the Archer successor cutoffs. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherBinaryRunCounts
import D5.S3.Combinatorics.RotationAvoidance.ArcherBinarySideEncoding
import D5.S3.Combinatorics.RotationAvoidance.ArcherPositionCutoffs
import Mathlib.Data.List.Induction
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeWhile

/-! An internal run has equal flanking bits. When every internal run is a singleton,
the bits between the initial zeros and the final constant run alternate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArcherCircular1432

open ArcherBinaryRunCounts

private def runFactor (bit : Bool) (k : ℕ) : List Bool :=
  bit :: (!bit) :: (!bit) :: (List.replicate k (!bit) ++ [bit])

private def ShortInternalRuns (bits : List Bool) : Prop :=
  ∀ bit k, ¬ (runFactor bit k <:+: bits)

private theorem length_runFactor (bit : Bool) (k : ℕ) : (runFactor bit k).length = k + 4 := by
  simp only [runFactor, List.length_cons, List.length_append, List.length_replicate,
    List.length_nil]

private theorem runFactor_at (bit : Bool) (k i : ℕ) (hi : i < (runFactor bit k).length) :
    (runFactor bit k)[i]? = some (if i = 0 ∨ i = k + 3 then bit else !bit) := by
  have hlength : i < k + 4 := (length_runFactor bit k) ▸ hi
  have hrun : runFactor bit k = bit :: (List.replicate (k + 2) (!bit) ++ [bit]) := rfl
  rw [hrun]
  cases i with
  | zero => rw [List.getElem?_cons_zero, if_pos (Or.inl rfl)]
  | succ j =>
    change (bit :: (List.replicate (k + 2) (!bit) ++ [bit]))[j + 1]? = _
    rw [List.getElem?_cons_succ, List.getElem?_append, List.length_replicate]
    by_cases hj : j < k + 2
    · rw [if_pos hj, List.getElem?_replicate_of_lt hj,
        if_neg (show ¬ (j + 1 = 0 ∨ j + 1 = k + 3) by omega)]
    · have he : j = k + 2 := by omega
      subst j
      rw [if_neg (Nat.lt_irrefl _), Nat.sub_self, List.getElem?_cons_zero,
        if_pos (Or.inr rfl)]

private theorem runFactor_getElem (bit : Bool) (k i : ℕ) (hi : i < (runFactor bit k).length) :
    (runFactor bit k)[i]'hi = if i = 0 ∨ i = k + 3 then bit else !bit :=
  Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (runFactor_at bit k i hi))

private theorem ofFn_at {n : ℕ} (color : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn color)[i]? = some (color ⟨i, hi⟩) := by
  rw [List.getElem?_ofFn, dif_pos hi]

private theorem hasLongInternalRun_iff_factor {n : ℕ} (color : Fin n → Bool) :
    HasLongInternalRun color ↔ ∃ bit k, runFactor bit k <:+: List.ofFn color := by
  constructor
  · rintro ⟨a, c, hgap, hac, hinterior⟩
    let k := c.val - a.val - 3
    have hfinish : k + 3 + a.val = c.val := by
      dsimp [k]
      omega
    have hcBound := c.isLt
    refine ⟨color a, k, List.infix_iff_getElem?.mpr ⟨a.val, ?_, ?_⟩⟩
    · simp only [length_runFactor, List.length_ofFn]
      omega
    · intro i hi
      have hi' : i < k + 4 := (length_runFactor _ _) ▸ hi
      have hb : i + a.val < n := by omega
      rw [ofFn_at color (i + a.val) hb, runFactor_getElem (color a) k i hi,
        Option.some.injEq]
      by_cases hzero : i = 0
      · have he : (⟨i + a.val, hb⟩ : Fin n) = a := Fin.ext (by
          change i + a.val = a.val
          omega)
        rw [he, if_pos (Or.inl hzero)]
      by_cases hlast : i = k + 3
      · have he : (⟨i + a.val, hb⟩ : Fin n) = c := Fin.ext (by
          change i + a.val = c.val
          rw [hlast]
          exact hfinish)
        rw [he, if_pos (Or.inr hlast), hac]
      · rw [if_neg (show ¬ (i = 0 ∨ i = k + 3) from fun h => h.elim hzero hlast)]
        apply Bool.eq_not_of_ne
        exact hinterior _ (Fin.lt_def.mpr (by change a.val < i + a.val; omega))
          (Fin.lt_def.mpr (by change i + a.val < c.val; omega))
  · rintro ⟨bit, k, hfactor⟩
    obtain ⟨start, hbound, hread⟩ := List.infix_iff_getElem?.mp hfactor
    have hb : k + 4 + start ≤ n := by
      simpa only [length_runFactor, List.length_ofFn] using hbound
    let a : Fin n := ⟨start, by omega⟩
    let c : Fin n := ⟨k + 3 + start, by omega⟩
    have read (i : ℕ) (hi : i < k + 4) :
        color ⟨i + start, by omega⟩ = if i = 0 ∨ i = k + 3 then bit else !bit := by
      have hi' : i < (runFactor bit k).length := (length_runFactor bit k).symm ▸ hi
      have he := hread i hi'
      rw [ofFn_at color (i + start) (by omega), runFactor_getElem bit k i hi'] at he
      exact Option.some.inj he
    have ha : color a = bit := by
      have he := read 0 (by omega)
      rw [if_pos (Or.inl rfl)] at he
      have hzero : (⟨0 + start, by omega⟩ : Fin n) = a := Fin.ext (Nat.zero_add start)
      exact (congrArg color hzero).symm.trans he
    have hc : color c = bit := by
      have he := read (k + 3) (by omega)
      rw [if_pos (Or.inr rfl)] at he
      exact he
    refine ⟨a, c, ?_, ha.trans hc.symm, ?_⟩
    · change start + 2 < k + 3 + start
      omega
    · intro z haz hzc
      have hlo : start < z.val := Fin.lt_def.mp haz
      have hhi : z.val < k + 3 + start := Fin.lt_def.mp hzc
      let i := z.val - start
      have hi : i + start = z.val := by dsimp [i]; omega
      have hindex : (⟨i + start, by omega⟩ : Fin n) = z := Fin.ext hi
      have hzero : i ≠ 0 := by omega
      have hlast : i ≠ k + 3 := by omega
      have hz : color z = !bit := by
        have he := read i (by omega)
        rw [if_neg (show ¬ (i = 0 ∨ i = k + 3) from fun h => h.elim hzero hlast)] at he
        exact (congrArg color hindex).symm.trans he
      rw [ha, hz]
      exact Bool.not_ne_self bit

private theorem shortInternalRuns_ofFn {n : ℕ} (color : Fin n → Bool) :
    ShortInternalRuns (List.ofFn color) ↔ ¬ HasLongInternalRun color := by
  rw [hasLongInternalRun_iff_factor]
  exact ⟨fun h ⟨bit, k, hf⟩ => h bit k hf, fun h bit k hf => h ⟨bit, k, hf⟩⟩

private theorem short_tail {bit : Bool} {bits : List Bool}
    (h : ShortInternalRuns (bit :: bits)) : ShortInternalRuns bits :=
  fun flank k hf => h flank k (List.infix_cons hf)

private theorem short_cons {bit : Bool} {bits : List Bool} (h : ShortInternalRuns bits)
    (hprefix : ∀ k, ¬ (runFactor bit k <+: bit :: bits)) : ShortInternalRuns (bit :: bits) := by
  intro flank k hf
  rcases List.infix_cons_iff.mp hf with hp | hf
  · have hp' : flank :: (!flank) :: (!flank) :: (List.replicate k (!flank) ++ [flank])
        <+: bit :: bits := hp
    have he : flank = bit := (List.cons_prefix_cons.mp hp').1
    subst flank
    exact hprefix k hp
  · exact h flank k hf

private theorem short_cons_same (bit : Bool) {bits : List Bool}
    (h : ShortInternalRuns (bit :: bits)) : ShortInternalRuns (bit :: bit :: bits) := by
  apply short_cons h
  intro k hp
  change bit :: (!bit) :: _ <+: bit :: bit :: bits at hp
  exact Bool.not_ne_self bit (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp hp).2).1

private theorem short_cons_step {a b c : Bool} {bits : List Bool} (hne : b ≠ c)
    (h : ShortInternalRuns (b :: c :: bits)) : ShortInternalRuns (a :: b :: c :: bits) := by
  apply short_cons h
  intro k hp
  change a :: (!a) :: (!a) :: _ <+: a :: b :: c :: bits at hp
  obtain ⟨hb, hc⟩ := List.cons_prefix_cons.mp (List.cons_prefix_cons.mp hp).2
  exact hne (hb.symm.trans (List.cons_prefix_cons.mp hc).1)

private theorem short_before_replicate (a b : Bool) (k : ℕ) :
    ShortInternalRuns (a :: List.replicate k b) := by
  have hconstant : ShortInternalRuns (List.replicate k b) := by
    intro bit q hf
    have hflank : bit ∈ runFactor bit q := by simp [runFactor]
    have hinner : (!bit) ∈ runFactor bit q := by simp [runFactor]
    exact Bool.not_ne_self bit
      ((List.eq_of_mem_replicate (hf.mem hinner)).trans
        (List.eq_of_mem_replicate (hf.mem hflank)).symm)
  apply short_cons hconstant
  intro q hp
  have htail : (!a) :: (!a) :: (List.replicate q (!a) ++ [a]) <+: List.replicate k b :=
    (List.cons_prefix_cons.mp
      (show a :: ((!a) :: (!a) :: (List.replicate q (!a) ++ [a])) <+:
        a :: List.replicate k b from hp)).2
  have hinner : (!a) ∈ (!a) :: (!a) :: (List.replicate q (!a) ++ [a]) := by simp
  have hflank : a ∈ (!a) :: (!a) :: (List.replicate q (!a) ++ [a]) := by simp
  exact Bool.not_ne_self a
    ((List.eq_of_mem_replicate (htail.subset hinner)).trans
      (List.eq_of_mem_replicate (htail.subset hflank)).symm)

/-- Split a list at the first bit different from the given color. -/
private theorem split_initial_run (bit : Bool) (bits : List Bool) :
    (∃ k, bits = List.replicate k bit) ∨
      ∃ k rest, bits = List.replicate k bit ++ (!bit) :: rest := by
  let p : Bool → Bool := fun b => b == bit
  have hprefix : bits.takeWhile p = List.replicate (bits.takeWhile p).length bit :=
    List.eq_replicate_of_mem fun b hb => by
      have hbit : p b = true := List.mem_takeWhile_imp (p := p) (l := bits) hb
      exact beq_iff_eq.mp hbit
  have hsplit := (List.takeWhile_append_dropWhile (p := p) (l := bits)).symm
  rw [hprefix] at hsplit
  cases hdrop : bits.dropWhile p with
  | nil =>
    exact Or.inl ⟨_, by simpa only [hdrop, List.append_nil] using hsplit⟩
  | cons b rest =>
    have hb : b ≠ bit := by
      have hp := List.head?_dropWhile_not p bits
      rw [hdrop] at hp
      change (b == bit) = false at hp
      intro he
      simp [he] at hp
    exact Or.inr ⟨_, rest, by simpa only [hdrop, Bool.eq_not_of_ne hb] using hsplit⟩

/-- Two equal bits just after a change must belong to the final run. -/
private theorem terminal_of_double {bit : Bool} {bits : List Bool}
    (h : ShortInternalRuns (bit :: (!bit) :: (!bit) :: bits)) :
    ∃ k, bits = List.replicate k (!bit) := by
  rcases split_initial_run (!bit) bits with hconstant | ⟨k, rest, he⟩
  · exact hconstant
  · rw [Bool.not_not] at he
    exact (h bit k ⟨[], rest, by
      simpa only [runFactor, List.nil_append, List.cons_append, List.append_assoc,
        List.singleton_append] using
        (congrArg (fun l => bit :: (!bit) :: (!bit) :: l) he.symm)⟩).elim

private theorem changed_grammar (bits : List Bool)
    (h : ShortInternalRuns (false :: true :: bits)) :
    (∃ q d, true :: bits = alternatingPairs q ++ List.replicate (d + 1) true) ∨
      ∃ q b, true :: bits = alternatingPairs (q + 1) ++ List.replicate b false := by
  revert h
  induction bits using List.twoStepInduction with
  | nil => exact fun _ => Or.inl ⟨0, 0, rfl⟩
  | singleton bit =>
    intro _
    cases bit
    · exact Or.inr ⟨0, 0, rfl⟩
    · exact Or.inl ⟨0, 1, rfl⟩
  | cons_cons b c bits ih _ =>
    intro h
    cases b with
    | true =>
      obtain ⟨d, hd⟩ := terminal_of_double (bit := false) h
      exact Or.inl ⟨0, d + 1, congrArg (fun l => true :: true :: l) hd⟩
    | false =>
      cases c with
      | false =>
        obtain ⟨d, hd⟩ := terminal_of_double (bit := true) (short_tail h)
        exact Or.inr ⟨0, d + 1, congrArg (fun l => true :: false :: false :: l) hd⟩
      | true =>
        rcases ih (short_tail (short_tail h)) with ⟨q, d, hd⟩ | ⟨q, b, hb⟩
        · exact Or.inl ⟨q + 1, d, congrArg (fun l => true :: false :: l) hd⟩
        · exact Or.inr ⟨q + 1, b, congrArg (fun l => true :: false :: l) hb⟩

private theorem grammar_of_short {bits : List Bool} (hhead : bits.head? = some false)
    (htrue : true ∈ bits) (hshort : ShortInternalRuns bits) :
    IsPositionLengthThree bits ∨ IsLengthFourException bits := by
  rcases split_initial_run false bits with ⟨k, hk⟩ | ⟨k, tail, hk⟩
  · rw [hk] at htrue
    exact (Bool.false_ne_true (List.eq_of_mem_replicate htrue).symm).elim
  · rw [show (!false) = true from rfl] at hk
    cases k with
    | zero =>
      rw [hk] at hhead
      have hbad : some true = some false := by
        simpa only [List.replicate_zero, List.nil_append, List.head?_cons] using hhead
      exact (Bool.false_ne_true (Option.some.inj hbad).symm).elim
    | succ a =>
      have hs : bits = List.replicate a false ++ (false :: true :: tail) := by
        simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using hk
      have htail : ShortInternalRuns (false :: true :: tail) := by
        intro bit q hf
        apply hshort bit q
        rw [hs]
        exact List.infix_append_of_infix_right hf
      rcases changed_grammar tail htail with ⟨q, d, hd⟩ | ⟨q, b, hb⟩
      · exact Or.inr ⟨a, q, d,
          hk.trans (congrArg (List.append (List.replicate (a + 1) false)) hd)⟩
      · exact Or.inl ⟨a, q, b,
          hk.trans (congrArg (List.append (List.replicate (a + 1) false)) hb)⟩

private theorem short_add_pairs (q : ℕ) (bits : List Bool)
    (h : ShortInternalRuns (false :: true :: bits)) :
    ShortInternalRuns (false :: (alternatingPairs q ++ (true :: bits))) := by
  induction q with
  | zero => exact h
  | succ q ih =>
    have hhead : ∃ tail, alternatingPairs q ++ (true :: bits) = true :: tail := by
      cases q <;> exact ⟨_, rfl⟩
    obtain ⟨tail, htail⟩ := hhead
    change ShortInternalRuns (false :: true :: false :: (alternatingPairs q ++ (true :: bits)))
    rw [htail] at ih ⊢
    exact short_cons_step (by decide : true ≠ false) (short_cons_step Bool.false_ne_true ih)

private theorem short_false_prefix (a : ℕ) {bits : List Bool}
    (h : ShortInternalRuns (false :: bits)) :
    ShortInternalRuns (List.replicate (a + 1) false ++ bits) := by
  induction a with
  | zero => exact h
  | succ a ih => exact short_cons_same false ih

private theorem pairs_succ_append (q : ℕ) (tail : List Bool) :
    alternatingPairs (q + 1) ++ tail = alternatingPairs q ++ (true :: false :: tail) := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg (fun l => true :: false :: l) ih

private theorem short_position_word (a q b : ℕ) :
    ShortInternalRuns (positionThreeWord a q b) := by
  unfold positionThreeWord
  rw [pairs_succ_append]
  apply short_false_prefix
  apply short_add_pairs
  exact short_cons_step (by decide : true ≠ false) (short_before_replicate true false (b + 1))

private theorem short_exception_word (a q d : ℕ) :
    ShortInternalRuns (exceptionWord a q d) :=
  short_false_prefix a (short_add_pairs q _ (short_before_replicate false true (d + 1)))

private theorem position_word_last (a q b : ℕ) :
    (positionThreeWord a q b).getLast? = some false := by
  rw [positionThreeWord, pairs_succ_append, ← List.append_assoc, List.getLast?_append_cons,
    List.getLast?_cons_cons]
  change (List.replicate (b + 1) false).getLast? = some false
  simp [List.getLast?_replicate]

private theorem exception_word_last (a q d : ℕ) : (exceptionWord a q d).getLast? = some true := by
  simp [exceptionWord, List.getLast?_replicate]

private theorem head_ofFn_succ {m : ℕ} (color : Fin (m + 1) → Bool) :
    (List.ofFn color).head? = some (color 0) := by
  simp only [List.ofFn_succ, List.head?_cons]

private theorem last_ofFn_succ {m : ℕ} (color : Fin (m + 1) → Bool) :
    (List.ofFn color).getLast? = some (color (Fin.last m)) := by
  rw [List.ofFn_succ_last, List.getLast?_concat]

private theorem crosses_of_pair {m : ℕ} {color : Fin (m + 1) → Bool}
    (h : [true, false] <:+: List.ofFn color) : Crosses color := by
  obtain ⟨start, hbound, hread⟩ := List.infix_iff_getElem?.mp h
  have hb : 2 + start ≤ m + 1 := by
    simpa only [List.length_cons, List.length_nil, List.length_ofFn] using hbound
  have htrue : (List.ofFn color)[start]? = some true := by
    have hvalue : ([true, false] : List Bool)[0] = true := rfl
    simpa only [Nat.zero_add, hvalue] using hread 0 (by decide)
  have hfalse : (List.ofFn color)[1 + start]? = some false := hread 1 (by decide)
  rw [ofFn_at color start (by omega)] at htrue
  rw [ofFn_at color (1 + start) (by omega)] at hfalse
  refine ⟨⟨start, by omega⟩, ⟨1 + start, by omega⟩, ?_,
    Option.some.inj htrue, Option.some.inj hfalse⟩
  exact Fin.lt_def.mpr (show start < 1 + start by omega)

/-- The positional length-three grammar is the crossing class with false endpoints
and singleton internal runs. -/
theorem position_three_grammar_iff {m : ℕ} (color : Fin (m + 1) → Bool) :
    ArcherBinaryRunCounts.IsPositionLengthThree (List.ofFn color) ↔
      color 0 = false ∧ Crosses color ∧ ¬ HasLongInternalRun color ∧
        color (Fin.last m) = false := by
  constructor
  · rintro ⟨a, q, b, hw⟩
    have hz : (List.ofFn color).head? = some false := by
      simp only [hw, positionThreeWord, List.replicate_succ, List.cons_append, List.head?_cons]
    have hp : [true, false] <:+: List.ofFn color := by
      rw [hw]
      exact List.infix_append' (List.replicate (a + 1) false) [true, false]
        (alternatingPairs q ++ List.replicate b false)
    have hs : ShortInternalRuns (List.ofFn color) := hw.symm ▸ short_position_word a q b
    exact ⟨Option.some.inj ((head_ofFn_succ color).symm.trans hz), crosses_of_pair hp,
      (shortInternalRuns_ofFn color).mp hs,
      Option.some.inj ((last_ofFn_succ color).symm.trans (hw.symm ▸ position_word_last a q b))⟩
  · rintro ⟨hzero, hcross, hshort, hlast⟩
    have htrue : true ∈ List.ofFn color := by
      obtain ⟨i, _, _, hi, _⟩ := hcross
      exact List.mem_ofFn.mpr ⟨i, hi⟩
    rcases grammar_of_short ((head_ofFn_succ color).trans (congrArg some hzero)) htrue
        ((shortInternalRuns_ofFn color).mpr hshort) with hposition | ⟨a, q, d, hw⟩
    · exact hposition
    · have h := (last_ofFn_succ color).symm.trans
        (show (List.ofFn color).getLast? = some true from hw.symm ▸ exception_word_last a q d)
      exact (Bool.false_ne_true (hlast.symm.trans (Option.some.inj h))).elim

/-- The common length-four exception grammar has endpoints zero and one
and singleton internal runs. -/
theorem length_four_exception_grammar_iff {m : ℕ} (color : Fin (m + 1) → Bool) :
    ArcherBinaryRunCounts.IsLengthFourException (List.ofFn color) ↔
      color 0 = false ∧ color (Fin.last m) = true ∧ ¬ HasLongInternalRun color := by
  constructor
  · rintro ⟨a, q, d, hw⟩
    have hend : (List.ofFn color).head? = some false ∧
        (List.ofFn color).getLast? = some true := by
      rw [hw]
      exact ⟨rfl, exception_word_last a q d⟩
    have he := (ArcherBinaryRunCounts.endpoints_iff (Nat.succ_pos m) color).mp hend
    change color 0 = false ∧ color (Fin.last m) = true at he
    have hs : ShortInternalRuns (List.ofFn color) := hw.symm ▸ short_exception_word a q d
    exact ⟨he.1, he.2, (shortInternalRuns_ofFn color).mp hs⟩
  · rintro ⟨hzero, hlast, hshort⟩
    have htrue : true ∈ List.ofFn color := List.mem_ofFn.mpr ⟨Fin.last m, hlast⟩
    rcases grammar_of_short ((head_ofFn_succ color).trans (congrArg some hzero)) htrue
        ((shortInternalRuns_ofFn color).mpr hshort) with ⟨a, q, b, hw⟩ | hexception
    · have h := (last_ofFn_succ color).symm.trans
        (show (List.ofFn color).getLast? = some false from hw.symm ▸ position_word_last a q b)
      exact (Bool.false_ne_true (hlast.symm.trans (Option.some.inj h)).symm).elim
    · exact hexception

end ArcherCircular1432
