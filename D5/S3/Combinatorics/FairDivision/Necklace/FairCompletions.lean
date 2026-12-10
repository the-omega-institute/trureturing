/- GID: D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/Necklace/FairCompletions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fair completions exist under the colour quotas and are connected by same-colour exchanges. -/

import D5.S3.Combinatorics.FairDivision.Necklace.CutCompletion
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Choose

namespace D5.S3.Combinatorics.FairDivision.Necklace.FairCompletions

open scoped symmDiff

variable {n k : ℕ}

/-- A full assignment is represented by its plus positions. -/
abbrev Assignment (n : ℕ) := Finset (Fin n)

/-- True is plus, false is minus, and none leaves the position unassigned. -/
abbrev Partial (n : ℕ) := Fin n → Option Bool

def fibre (colour : Fin n → Fin k) (c : Fin k) : Assignment n :=
  Finset.univ.filter fun i => colour i = c

def plusIn (colour : Fin n → Fin k) (c : Fin k) (A : Assignment n) : Assignment n :=
  A.filter fun i => colour i = c

def fixed (colour : Fin n → Fin k) (p : Partial n) (c : Fin k) (s : Bool) :
    Assignment n :=
  (fibre colour c).filter fun i => p i = some s

def Fair (colour : Fin n → Fin k) (A : Assignment n) : Prop :=
  ∀ c, (plusIn colour c A).card = (fibre colour c \ plusIn colour c A).card

def Extends (p : Partial n) (A : Assignment n) : Prop :=
  ∀ i, (p i = some true → i ∈ A) ∧ (p i = some false → i ∉ A)

def NoOverfill (colour : Fin n → Fin k) (p : Partial n) : Prop :=
  ∀ c s, (fixed colour p c s).card ≤ (fibre colour c).card / 2

abbrev Completion (colour : Fin n → Fin k) (p : Partial n) :=
  {A : Assignment n // Fair colour A ∧ Extends p A}

@[simp] theorem mem_fibre {colour : Fin n → Fin k} {c : Fin k} {i : Fin n} :
    i ∈ fibre colour c ↔ colour i = c := by
  simp [fibre]

private theorem plus_in_subset (colour : Fin n → Fin k) (c : Fin k) (A : Assignment n) :
    plusIn colour c A ⊆ fibre colour c :=
  fun _ hi => mem_fibre.mpr (Finset.mem_filter.mp hi).2

private theorem card_minus_add_card_plus
    (colour : Fin n → Fin k) (c : Fin k) (A : Assignment n) :
    (fibre colour c \ plusIn colour c A).card + (plusIn colour c A).card =
      (fibre colour c).card :=
  Finset.card_sdiff_add_card_eq_card (plus_in_subset colour c A)

theorem fair_iff_card_plus_eq_half {colour : Fin n → Fin k} {A : Assignment n}
    (evenFibre : ∀ c, Even (fibre colour c).card) :
    Fair colour A ↔ ∀ c, (plusIn colour c A).card = (fibre colour c).card / 2 := by
  constructor
  · intro h c
    have htotal := card_minus_add_card_plus colour c A
    have heq := h c
    omega
  · intro h c
    have htotal := card_minus_add_card_plus colour c A
    have heven := Nat.even_iff.mp (evenFibre c)
    have hhalf := h c
    omega

/-- A fair completion exists exactly when the prescribed signs fit in every colour. -/
theorem nonempty_completion_iff {colour : Fin n → Fin k} {p : Partial n}
    (evenFibre : ∀ c, Even (fibre colour c).card) :
    Nonempty (Completion colour p) ↔ NoOverfill colour p := by
  constructor
  · rintro ⟨⟨A, hfair, hextends⟩⟩ c s
    have hp := (fair_iff_card_plus_eq_half evenFibre).mp hfair c
    cases s with
    | true =>
      rw [← hp]
      apply Finset.card_le_card
      intro i hi
      have ⟨hc, hs⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(hextends i).1 hs, mem_fibre.mp hc⟩
    | false =>
      rw [← hp, hfair c]
      apply Finset.card_le_card
      intro i hi
      have ⟨hc, hs⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_sdiff.mpr ⟨hc, fun h => (hextends i).2 hs (Finset.mem_filter.mp h).1⟩
  · intro h
    have hfibre (c : Fin k) :
        ∃ S : Assignment n, fixed colour p c true ⊆ S ∧
          S ⊆ fibre colour c \ fixed colour p c false ∧
          S.card = (fibre colour c).card / 2 := by
      have hsubset : fixed colour p c true ⊆ fibre colour c \ fixed colour p c false := by
        intro i hi
        have ⟨hc, hs⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_sdiff.mpr ⟨hc, ?_⟩
        intro hj
        have ht := (Finset.mem_filter.mp hj).2
        rw [hs] at ht
        cases ht
      have htotal : (fibre colour c \ fixed colour p c false).card +
          (fixed colour p c false).card = (fibre colour c).card :=
        Finset.card_sdiff_add_card_eq_card
          (Finset.filter_subset (fun i => p i = some false) (fibre colour c))
      have hminus := h c false
      apply Finset.exists_subsuperset_card_eq hsubset (h c true)
      omega
    choose S hplus hallowed hcard using hfibre
    let A : Assignment n := Finset.univ.filter fun i => i ∈ S (colour i)
    have hA (i : Fin n) : i ∈ A ↔ i ∈ S (colour i) := by simp [A]
    have hf (c : Fin k) : plusIn colour c A = S c := by
      ext i
      rw [plusIn, Finset.mem_filter, hA i]
      constructor
      · rintro ⟨hi, hc⟩
        simpa only [hc] using hi
      · intro hi
        have hc := mem_fibre.mp (Finset.mem_sdiff.mp (hallowed c hi)).1
        exact ⟨by simpa only [hc] using hi, hc⟩
    refine ⟨⟨A, (fair_iff_card_plus_eq_half evenFibre).mpr (fun c => (hf c).symm ▸ hcard c),
      fun i => ⟨?_, ?_⟩⟩⟩
    · intro hi
      exact (hA i).mpr (hplus (colour i) (Finset.mem_filter.mpr ⟨mem_fibre.mpr rfl, hi⟩))
    · intro hi hm
      have hall := Finset.mem_sdiff.mp (hallowed (colour i) ((hA i).mp hm))
      exact hall.2 (Finset.mem_filter.mpr ⟨mem_fibre.mpr rfl, hi⟩)

/-- Exchange the signs at two unassigned positions of the same colour. -/
def Exchange (colour : Fin n → Fin k) (p : Partial n) (A B : Assignment n) : Prop :=
  ∃ i j, p i = none ∧ p j = none ∧ colour i = colour j ∧
    i ∈ A ∧ j ∉ A ∧ B = insert j (A.erase i)

private theorem exchange_symm {colour : Fin n → Fin k} {p : Partial n}
    {A B : Assignment n} (h : Exchange colour p A B) : Exchange colour p B A := by
  obtain ⟨i, j, hi, hj, hc, hiA, hjA, rfl⟩ := h
  have hij : i ≠ j := fun e => hjA (e ▸ hiA)
  refine ⟨j, i, hj, hi, hc.symm, Finset.mem_insert_self _ _, by simp [hij], ?_⟩
  ext x
  by_cases hxi : x = i
  · subst x
    simp [hiA]
  by_cases hxj : x = j
  · subst x
    simp [hjA, Ne.symm hij]
  · simp [hxi, hxj]

/-- The exchange graph on fair completions of a fixed partial assignment. -/
def graph (colour : Fin n → Fin k) (p : Partial n) : SimpleGraph (Completion colour p) where
  Adj A B := Exchange colour p A.val B.val
  symm := ⟨fun _ _ => exchange_symm⟩
  loopless := ⟨by
    intro A h
    obtain ⟨i, j, hi, hj, hc, hiA, hjA, heq⟩ := h
    exact hjA (heq.symm ▸ Finset.mem_insert_self j (A.val.erase i))⟩

private theorem plus_in_exchange_card {colour : Fin n → Fin k} {A : Assignment n}
    {i j : Fin n} (hc : colour i = colour j) (hi : i ∈ A) (hj : j ∉ A) (c : Fin k) :
    (plusIn colour c (insert j (A.erase i))).card = (plusIn colour c A).card := by
  unfold plusIn
  rw [Finset.filter_insert, Finset.filter_erase]
  by_cases hjc : colour j = c
  · have hic : colour i = c := hc.trans hjc
    rw [ite_eq_left hjc, Finset.card_insert_of_notMem]
    · exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hi, hic⟩)
    · exact fun h => hj (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
  · rw [ite_eq_right hjc, Finset.erase_eq_of_notMem]
    exact fun h => hjc (hc.symm.trans (Finset.mem_filter.mp h).2)

private theorem exchange_preserves {colour : Fin n → Fin k} {p : Partial n}
    {A B : Assignment n} (h : Exchange colour p A B) (hA : Fair colour A ∧ Extends p A) :
    Fair colour B ∧ Extends p B := by
  obtain ⟨i, j, hi, hj, hc, hiA, hjA, rfl⟩ := h
  constructor
  · intro c
    have hbefore := card_minus_add_card_plus colour c A
    have hafter := card_minus_add_card_plus colour c (insert j (A.erase i))
    have hcard := plus_in_exchange_card hc hiA hjA c
    have hfair := hA.1 c
    omega
  · intro x
    have hfixed (s : Bool) (hs : p x = some s) : x ≠ i ∧ x ≠ j := by
      constructor
      · rintro rfl
        rw [hi] at hs
        cases hs
      · rintro rfl
        rw [hj] at hs
        cases hs
    constructor
    · intro hs
      obtain ⟨hxi, hxj⟩ := hfixed true hs
      simpa [hxi, hxj] using (hA.2 x).1 hs
    · intro hs
      obtain ⟨hxi, hxj⟩ := hfixed false hs
      simpa [hxi, hxj] using (hA.2 x).2 hs

private theorem exists_reverse_mismatch {colour : Fin n → Fin k} {A B : Assignment n}
    (hA : Fair colour A) (hB : Fair colour B) {i : Fin n} (hiA : i ∈ A) (hiB : i ∉ B) :
    ∃ j, j ∉ A ∧ j ∈ B ∧ colour i = colour j := by
  let c := colour i
  have hcard : (plusIn colour c A).card = (plusIn colour c B).card := by
    have ha := hA c
    have hb := hB c
    have hta := card_minus_add_card_plus colour c A
    have htb := card_minus_add_card_plus colour c B
    omega
  have hi : i ∈ plusIn colour c A \ plusIn colour c B :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hiA, rfl⟩, fun h => hiB (Finset.mem_filter.mp h).1⟩
  have hpos := Finset.card_pos.mpr ⟨i, hi⟩
  rw [Finset.card_sdiff_comm hcard] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  obtain ⟨hjB, hjA⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨hjB, hc⟩ := Finset.mem_filter.mp hjB
  exact ⟨j, fun h => hjA (Finset.mem_filter.mpr ⟨h, hc⟩), hjB, hc.symm⟩

private theorem unassigned_of_mismatch {p : Partial n} {A B : Assignment n}
    (hA : Extends p A) (hB : Extends p B) {i : Fin n} (hiA : i ∈ A) (hiB : i ∉ B) :
    p i = none := by
  cases hi : p i with
  | none => rfl
  | some s =>
    cases s with
    | true => exact False.elim (hiB ((hB i).1 hi))
    | false => exact False.elim ((hA i).2 hi hiA)

private theorem symm_diff_exchange_card_lt {A B : Assignment n} {i j : Fin n}
    (hiA : i ∈ A) (hiB : i ∉ B) (hjA : j ∉ A) (hjB : j ∈ B) :
    (insert j (A.erase i) ∆ B).card < (A ∆ B).card := by
  have hij : i ≠ j := fun e => hjA (e ▸ hiA)
  have hsubset : insert j (A.erase i) ∆ B ⊆ A ∆ B := by
    intro x hx
    have hxi : x ≠ i := by
      rintro rfl
      simp [Finset.mem_symmDiff, hij, hiB] at hx
    have hxj : x ≠ j := by
      rintro rfl
      simp [Finset.mem_symmDiff, hjB] at hx
    simpa [Finset.mem_symmDiff, hxi, hxj] using hx
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset hsubset).mpr
    ⟨i, Finset.mem_symmDiff.mpr (Or.inl ⟨hiA, hiB⟩),
      by simp [Finset.mem_symmDiff, hij, hiB]⟩

/-- Any two fair completions are joined by a walk in the exchange graph. -/
theorem reachable {colour : Fin n → Fin k} {p : Partial n} (A B : Completion colour p) :
    (graph colour p).Reachable A B := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  generalize hd : (A.val ∆ B.val).card = d
  induction d using Nat.strong_induction_on generalizing A with
  | h d ih =>
    by_cases heq : A.val = B.val
    · exact (Subtype.ext heq).symm ▸ Relation.ReflTransGen.refl
    have hne : (A.val ∆ B.val).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (fun h => heq (Finset.symmDiff_eq_empty.mp h))
    obtain ⟨x, hx⟩ := hne
    have hpair : ∃ i j, i ∈ A.val ∧ i ∉ B.val ∧ j ∉ A.val ∧ j ∈ B.val ∧
        colour i = colour j := by
      rcases Finset.mem_symmDiff.mp hx with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
      · obtain ⟨j, hjA, hjB, hc⟩ := exists_reverse_mismatch A.property.1 B.property.1 hxA hxB
        exact ⟨x, j, hxA, hxB, hjA, hjB, hc⟩
      · obtain ⟨i, hiB, hiA, hc⟩ := exists_reverse_mismatch B.property.1 A.property.1 hxB hxA
        exact ⟨i, x, hiA, hiB, hxA, hxB, hc.symm⟩
    obtain ⟨i, j, hiA, hiB, hjA, hjB, hc⟩ := hpair
    have hi := unassigned_of_mismatch A.property.2 B.property.2 hiA hiB
    have hj := unassigned_of_mismatch B.property.2 A.property.2 hjB hjA
    have hedge : Exchange colour p A.val (insert j (A.val.erase i)) :=
      ⟨i, j, hi, hj, hc, hiA, hjA, rfl⟩
    let C : Completion colour p := ⟨_, exchange_preserves hedge A.property⟩
    have hlt : (C.val ∆ B.val).card < d := hd ▸ symm_diff_exchange_card_lt hiA hiB hjA hjB
    exact (ih _ hlt C rfl).head (show (graph colour p).Adj A C from hedge)

/-- The sign at each position of a full assignment. -/
def sign (A : Assignment n) (i : Fin n) : Bool :=
  decide (i ∈ A)

/-- The list representation reads the same positions in necklace order. -/
theorem completes_iff_extends (p : Partial n) (A : Assignment n) :
    CutCompletion.Completes (List.ofFn p) (List.ofFn (sign A)) ↔ Extends p A := by
  unfold CutCompletion.Completes
  rw [List.map_ofFn, CutCompletion.extends_iff_length_and_lookup]
  simp only [List.length_ofFn, true_and]
  simp only [List.getElem?_ofFn, Function.comp_apply]
  constructor
  · intro h i
    have hs (s : Bool) (hi : p i = some s) : sign A i = s := by
      simpa [i.isLt] using h i.val s (by simp [i.isLt, hi])
    exact ⟨fun hi => of_decide_eq_true (hs true hi), fun hi => of_decide_eq_false (hs false hi)⟩
  · intro h i s hi
    by_cases hlt : i < n
    · let j : Fin n := ⟨i, hlt⟩
      have hp : p j = some s := by simpa [hlt] using hi
      have hs : sign A j = s := by
        cases s with
        | true => exact decide_eq_true ((h j).1 hp)
        | false => exact decide_eq_false ((h j).2 hp)
      simpa [hlt] using hs
    · simp [hlt] at hi

/-- Every completing list is the ordered sign word of an extending assignment. -/
theorem completes_iff_exists_assignment (p : Partial n) (w : List Bool) :
    CutCompletion.Completes (List.ofFn p) w ↔
      ∃ A : Assignment n, Extends p A ∧ List.ofFn (sign A) = w := by
  constructor
  · intro h
    have hw : w.length = n := h.length_eq_of_completes.symm.trans List.length_ofFn
    subst n
    let f : Fin w.length → Bool := fun i => w[i.val]
    let A : Assignment w.length := Finset.univ.filter fun i => f i = true
    have hsign : sign A = f := by
      funext i
      cases hfi : f i <;> simp [sign, A, hfi]
    have hword : List.ofFn (sign A) = w := by
      rw [hsign]
      exact List.ofFn_getElem
    exact ⟨A, (completes_iff_extends p A).mp (hword.symm ▸ h), hword⟩
  · rintro ⟨A, hA, rfl⟩
    exact (completes_iff_extends p A).mpr hA

end FairCompletions
