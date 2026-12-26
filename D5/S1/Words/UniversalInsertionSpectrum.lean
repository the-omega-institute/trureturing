/- GID: D5/S1/Words/UniversalInsertionSpectrum
   generality: G
   mirror-B: D5/B/S1/Words/UniversalInsertionSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed regular binary host realizes every positive insertion spectrum containing one. -/

import D5.S1.Words.IterationDepthNoGap
import Batteries.Tactic.OpenPrivate

/-!
# Universal spectra of minimum insertion degrees

Use the literal insertion stages of Hughes, arXiv:2608.27755v2, §2.
The construction in Trureturing Research 431 fixes one host language.
The prescribed set can be infinite and need not be computable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.UniversalInsertionSpectrum

open D5.S1.Words.IterationDepthNoGap

/-- A pair of adjacent copies of the source letter occurs in the word. -/
def adjacent (w : List Bool) : Prop := ∃ x y, w = x ++ true :: true :: y

/-- The fixed host language is the union of the pure b words and words containing aa. -/
def host : Set (List Bool) := {w | true ∉ w ∨ adjacent w}

/-- Lengths of unary source words encode the prescription. -/
def source (S : Set ℕ) : Set (List Bool) := {w | ∃ n ∈ S, w = List.replicate n true}

/-- Take the minimum positive stage separately for each output, over all source and host pairs. -/
def degrees (A B : Set (List Bool)) : Set ℕ :=
  {k | 0 < k ∧ ∃ w, w ∈ fixedDegreeInsertion k A B ∧
    ∀ j, 0 < j → w ∈ fixedDegreeInsertion j A B → k ≤ j}

open private pairOutput baseWord sourceWord from D5.S1.Words.IterationDepthNoGap

private theorem adjacent_cons (c : Bool) (w : List Bool) :
    adjacent (c :: w) ↔ (c = true ∧ w.head? = some true) ∨ adjacent w := by
  constructor
  · rintro ⟨_ | ⟨d, x⟩, y, he⟩
    · simp only [List.nil_append, List.cons.injEq] at he
      exact Or.inl ⟨he.1, by rw [he.2]; rfl⟩
    · exact Or.inr ⟨x, y, (List.cons.inj he).2⟩
  · rintro (⟨rfl, ht⟩ | ⟨x, y, rfl⟩)
    · cases w with
      | nil => simp at ht
      | cons d w =>
        have hd : d = true := Option.some.inj ht
        subst d
        exact ⟨[], w, rfl⟩
    · exact ⟨c :: x, y, rfl⟩

-- No a so far, trailing a, an earlier a but trailing b, or an aa already seen.
private def machine : DFA Bool (Fin 4) where
  start := 0
  step s c := if s = 3 then 3 else if c then (if s = 1 then 3 else 1)
    else if s = 0 then 0 else 2
  accept := {s | s = 0 ∨ s = 3}

private theorem accepts_from (w : List Bool) :
    (machine.evalFrom 0 w ∈ machine.accept ↔ true ∉ w ∨ adjacent w) ∧
    (machine.evalFrom 1 w ∈ machine.accept ↔ adjacent (true :: w)) ∧
    (machine.evalFrom 2 w ∈ machine.accept ↔ adjacent w) ∧
    machine.evalFrom 3 w ∈ machine.accept := by
  induction w with
  | nil =>
    have hn : ¬ adjacent [] := by
      rintro ⟨x, y, he⟩
      simp at he
    rw [adjacent_cons]
    simp [hn, machine]
  | cons c w ih =>
    obtain ⟨h₀, h₁, h₂, h₃⟩ := ih
    cases c
    · refine ⟨?_, ?_, ?_, h₃⟩
      · simpa [adjacent_cons] using (show machine.evalFrom 0 (false :: w) ∈ machine.accept ↔
          true ∉ w ∨ adjacent w from h₀)
      · rw [adjacent_cons, adjacent_cons]
        simpa using (show machine.evalFrom 1 (false :: w) ∈ machine.accept ↔ adjacent w from h₂)
      · rw [adjacent_cons]
        simpa using (show machine.evalFrom 2 (false :: w) ∈ machine.accept ↔ adjacent w from h₂)
    · refine ⟨?_, ?_, h₁, h₃⟩
      · simpa only [List.mem_cons, true_or, not_true_eq_false, false_or] using
          (show machine.evalFrom 0 (true :: w) ∈ machine.accept ↔ adjacent (true :: w) from h₁)
      · exact iff_of_true h₃ ⟨[], w, rfl⟩

private theorem host_regular : _root_.Language.IsRegular host := by
  refine ⟨Fin 4, inferInstance, machine, ?_⟩
  apply _root_.Language.ext
  intro w
  exact (accepts_from w).1

-- Inserting a unary block between two letters cannot destroy an adjacent pair of a's.
private theorem persist (x y : List Bool) (n : ℕ) (h : adjacent (x ++ y)) :
    adjacent (x ++ (List.replicate n true ++ y)) := by
  induction x with
  | nil =>
    simp only [List.nil_append] at h ⊢
    obtain ⟨l, r, rfl⟩ := h
    exact ⟨List.replicate n true ++ l, r, by simp⟩
  | cons c x ih =>
    rw [List.cons_append, adjacent_cons] at h ⊢
    rcases h with ⟨hc, hh⟩ | h
    · left
      refine ⟨hc, ?_⟩
      cases x with
      | cons => exact hh
      | nil =>
        cases n with
        | zero => exact hh
        | succ => rw [List.replicate_succ]; rfl
    · exact Or.inr (ih h)

private abbrev Pieces := List (List Bool × List Bool)

-- Counts add even when source pieces are empty.
private theorem mass (ps : Pieces) (t : List Bool) :
    (pairOutput ps t).count true =
      (sourceWord ps).count true + (baseWord ps t).count true := by
  induction ps with
  | nil => simp [pairOutput, sourceWord, baseWord]
  | cons p ps ih =>
    simp only [pairOutput, sourceWord, baseWord, List.map_cons, List.flatten_cons,
      List.count_append] at ih ⊢
    omega

private theorem sparse (ps : Pieces) (t pre : List Bool)
    (hu : ∀ c ∈ sourceWord ps, c = true)
    (hp : ¬ adjacent (pre ++ pairOutput ps t)) :
    ¬ adjacent (pre ++ baseWord ps t) ∧ (sourceWord ps).length ≤ ps.length := by
  induction ps generalizing pre with
  | nil => exact ⟨hp, le_rfl⟩
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    have hy : y = List.replicate y.length true := by
      exact List.eq_replicate_iff.mpr ⟨rfl, fun c hc => hu c (by
        simp [sourceWord, hc])⟩
    have hu' : ∀ c ∈ sourceWord ps, c = true := fun c hc =>
      hu c (by change c ∈ y ++ sourceWord ps; exact List.mem_append_right _ hc)
    have hn : ¬ adjacent ((pre ++ x) ++ (List.replicate y.length true ++ pairOutput ps t)) := by
      rw [← hy]
      simpa [pairOutput, List.append_assoc] using hp
    have ht : ¬ adjacent ((pre ++ x) ++ pairOutput ps t) :=
      fun h => hn (persist _ _ _ h)
    have hl : y.length ≤ 1 := by
      by_contra! h
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ y.length by omega)
      apply hn
      rw [hm, List.replicate_add]
      exact ⟨pre ++ x, List.replicate m true ++ pairOutput ps t, rfl⟩
    obtain ⟨hbase, hsize⟩ := ih (pre ++ x) hu' ht
    constructor
    · simpa [baseWord, List.append_assoc] using hbase
    · change (y ++ sourceWord ps).length ≤ ps.length + 1
      rw [List.length_append]
      omega

private theorem analyse {S : Set ℕ} (hS : ∀ n ∈ S, 0 < n)
    {k : ℕ} {w : List Bool} (hw : w ∈ fixedDegreeInsertion k (source S) host) :
    (¬ adjacent w → w.count true ∈ S ∧ w.count true ≤ k) ∧
    (w.count true = 2 → 2 ∈ S) := by
  obtain ⟨ps, rfl, t, hb, ⟨n, hn, he⟩, rfl⟩ := hw
  have hm := mass ps t
  simp [he, List.count_replicate] at hm
  have hb' : true ∉ baseWord ps t ∨ adjacent (baseWord ps t) := hb
  constructor
  · intro hp
    have hu := (List.eq_replicate_iff.mp he).2
    obtain ⟨h, hl⟩ := sparse ps t [] hu hp
    rw [he, List.length_replicate] at hl
    have hz := List.count_eq_zero_of_not_mem (hb'.resolve_right h)
    rw [hm, hz, Nat.add_zero]
    exact ⟨hn, hl⟩
  · intro hw
    rcases hb' with hb' | ⟨x, y, hx⟩
    · have hz := List.count_eq_zero_of_not_mem hb'
      rwa [show 2 = n by omega]
    · have hl : 2 ≤ (baseWord ps t).count true := by
        rw [hx, List.count_append, List.count_cons_self, List.count_cons_self]
        omega
      have := hS n hn
      omega

-- Delete all a's to obtain a pure b host. Reinsert each deleted a on its own.
private theorem singletons (w : List Bool) :
    ∃ (ps : Pieces) (t : List Bool), ps.length = w.count true ∧
      true ∉ baseWord ps t ∧ sourceWord ps = List.replicate (w.count true) true ∧
      pairOutput ps t = w := by
  induction w with
  | nil => exact ⟨[], [], rfl, by simp [baseWord], rfl, rfl⟩
  | cons c w ih =>
    obtain ⟨ps, t, hl, hb, hs, hw⟩ := ih
    cases c
    · rw [show (false :: w).count true = w.count true by simp]
      cases ps with
      | nil => exact ⟨[], false :: t, hl, by simpa [baseWord] using hb, hs, congrArg (false :: ·) hw⟩
      | cons p ps =>
        refine ⟨(false :: p.1, p.2) :: ps, t, hl, ?_, hs, ?_⟩
        · simpa [baseWord] using hb
        · exact congrArg (false :: ·) hw
    · rw [List.count_cons_self]
      refine ⟨([], [true]) :: ps, t, congrArg Nat.succ hl, hb, ?_, ?_⟩
      · rw [List.replicate_succ]
        exact congrArg (true :: ·) hs
      · exact congrArg (true :: ·) hw

private theorem split_all {S : Set ℕ} {w : List Bool} (h : w.count true ∈ S) :
    w ∈ fixedDegreeInsertion (w.count true) (source S) host := by
  obtain ⟨ps, t, hl, hb, hs, hw⟩ := singletons w
  exact ⟨ps, hl, t, Or.inl hb, ⟨_, h, hs⟩, hw⟩

private theorem one_piece {S : Set ℕ} (x y : List Bool) {n : ℕ}
    (hn : n ∈ S) (hb : x ++ y ∈ host) :
    x ++ (List.replicate n true ++ y) ∈ fixedDegreeInsertion 1 (source S) host := by
  refine ⟨[(x, List.replicate n true)], rfl, y, ?_, ⟨n, hn, ?_⟩, ?_⟩
  · simpa [baseWord] using hb
  · simp [sourceWord]
  · simp [pairOutput, List.append_assoc]

-- Protect one designated pair. If there is no third a, the source must have length two.
private theorem compress {S : Set ℕ} (h₁ : 1 ∈ S) {w : List Bool}
    (hp : adjacent w) (h₂ : w.count true = 2 → 2 ∈ S) :
    w ∈ fixedDegreeInsertion 1 (source S) host := by
  obtain ⟨x, y, rfl⟩ := hp
  by_cases hx : true ∈ x
  · obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hx
    have hb : l ++ (r ++ true :: true :: y) ∈ host :=
      Or.inr ⟨l ++ r, y, by simp⟩
    simpa [List.append_assoc] using one_piece l _ h₁ hb
  by_cases hy : true ∈ y
  · obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hy
    have hb : (x ++ true :: true :: l) ++ r ∈ host :=
      Or.inr ⟨x, l ++ r, by simp⟩
    simpa [List.append_assoc] using one_piece _ r h₁ hb
  have ht := h₂ (by simp [List.count_append, List.count_eq_zero_of_not_mem hx,
    List.count_eq_zero_of_not_mem hy])
  exact one_piece x y ht (Or.inl (by simp [hx, hy]))

private def alternating : ℕ → List Bool
  | 0 => []
  | n + 1 => false :: true :: alternating n

private theorem alternating_spec (n : ℕ) :
    (alternating n).count true = n ∧ ¬ adjacent (alternating n) ∧
    (alternating n).head? ≠ some true := by
  induction n with
  | zero => simp [alternating, adjacent]
  | succ n ih =>
    simp [alternating, adjacent_cons, ih.1, ih.2.1, ih.2.2]

/-- One regular host realizes every prescription of positive degrees containing one. -/
theorem universal :
    _root_.Language.IsRegular host ∧
    ∀ S : Set ℕ, 1 ∈ S → (∀ n ∈ S, 0 < n) → degrees (source S) host = S := by
  refine ⟨host_regular, ?_⟩
  intro S h₁ hS
  ext k
  constructor
  · rintro ⟨hk, w, hw, hmin⟩
    obtain ⟨hs, ht⟩ := analyse hS hw
    by_cases hp : adjacent w
    · have := hmin 1 (by decide) (compress h₁ hp ht)
      rwa [show k = 1 by omega]
    · obtain ⟨hn, hl⟩ := hs hp
      have he := le_antisymm (hmin _ (hS _ hn) (split_all hn)) hl
      rwa [he]
  · intro hk
    obtain ⟨hc, hp, _⟩ := alternating_spec k
    refine ⟨hS _ hk, alternating k, ?_, ?_⟩
    · have hw := split_all (S := S) (w := alternating k) (by rwa [hc])
      rwa [hc] at hw
    · intro j _ hw
      simpa only [hc] using ((analyse hS hw).1 hp).2

end D5.S1.Words.UniversalInsertionSpectrum
