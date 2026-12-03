/- GID: D5/S1/Words/DoubleOccurrence/PairBound
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/PairBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A word of recurrence index two has at most four maximal mate pairs. -/

import D5.S1.Words.DoubleOccurrence.Reduction
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Prod

namespace DoubleOccurrence

/-- Filtering a word gives a strictly increasing embedding of the retained positions. -/
theorem filter_positions (word : List α) (keep : α → Bool) :
    ∃ e : Fin (word.filter keep).length ↪ Fin word.length,
      (∀ i j, i < j → e i < e j) ∧
      (∀ x, (∃ i, e i = x) ↔ keep (word.get x) = true) ∧
      ∀ i, (word.filter keep).get i = word.get (e i) := by
  let positions := (List.finRange word.length).filter (fun x => keep (word.get x))
  have map : positions.map word.get = word.filter keep := by
    unfold positions
    change List.map word.get (List.filter (keep ∘ word.get) (List.finRange word.length)) = _
    rw [← List.filter_map, List.map_get_finRange]
  have len : (word.filter keep).length = positions.length := by
    rw [← map, List.length_map]
  let e (i : Fin (word.filter keep).length) := positions.get (i.cast len)
  have sorted : positions.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have inc : ∀ i j, i < j → e i < e j := by
    intro i j h
    exact sorted.rel_getElem_of_lt (i.cast len).isLt (j.cast len).isLt h
  have inj : Function.Injective e := by
    intro i j h
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact False.elim ((ne_of_lt (inc _ _ hlt)) h)
    · exact he
    · exact False.elim ((ne_of_lt (inc _ _ hgt)) h.symm)
  refine ⟨⟨e, inj⟩, inc, ?_, ?_⟩
  · intro x
    have hx : x ∈ positions ↔ keep (word.get x) = true := by simp [positions]
    rw [← hx, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.val, (i.cast len).isLt, hi⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨⟨i, by rwa [len]⟩, he⟩
  · intro i
    have eq := congrArg (fun xs : List α => xs[i.val]?) map
    rw [List.getElem?_eq_getElem (by rw [List.length_map, ← len]; exact i.isLt),
      List.getElem?_eq_getElem i.isLt, List.getElem_map] at eq
    exact (Option.some.inj eq).symm

theorem occursTwice_filter [DecidableEq α] {word : List α}
    (h : OccursTwice word) (keep : α → Bool) : OccursTwice (word.filter keep) := by
  intro a ha
  obtain ⟨hm, hk⟩ := List.mem_filter.mp ha
  rw [List.count_filter hk, h a hm]

theorem realizing_mates_commute {word rest : List α} {p : Mate word.length}
    {q : Mate rest.length} (real : p.Realizes word) (realRest : q.Realizes rest)
    (e : Fin rest.length ↪ Fin word.length) (get : ∀ i, rest.get i = word.get (e i)) :
    ∀ i, p (e i) = e (q i) := by
  intro i
  have same : rest.get i = rest.get (q i) := (realRest i (q i)).mpr (Or.inr rfl)
  rw [get i, get (q i)] at same
  exact ((real (e i) (e (q i))).mp same).resolve_left
    (fun h => q.ne_self i (e.injective h).symm)

namespace Mate

/-- The positions of the two components in a maximal pair as one finite set. -/
noncomputable def pairClass (p : Mate n) (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun y => p.SameBlock x y ∨ p.SameBlock (p x) y)

@[simp] theorem mem_pairClass {p : Mate n} {x y : Fin n} :
    y ∈ p.pairClass x ↔ p.SameBlock x y ∨ p.SameBlock (p x) y := by
  classical
  simp [pairClass]

@[simp] theorem pairClass_apply (p : Mate n) (x : Fin n) :
    p.pairClass (p x) = p.pairClass x := by
  ext y
  simp [or_comm]

theorem pairClass_eq_of_sameBlock {p : Mate n} {x y : Fin n} (h : p.SameBlock x y) :
    p.pairClass x = p.pairClass y := by
  have equiv {i j k : Fin n} (e : p.SameBlock i j) : p.SameBlock i k ↔ p.SameBlock j k :=
    ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ e), Relation.EqvGen.trans _ _ _ e⟩
  ext z
  simp only [mem_pairClass, equiv (k := z) h, equiv (k := z) (sameBlock_mate h)]

theorem pairClass_eq_iff {p : Mate n} {x y : Fin n} :
    p.pairClass x = p.pairClass y ↔ p.SameBlock x y ∨ p.SameBlock (p x) y := by
  constructor
  · intro h
    apply mem_pairClass.mp
    rw [h]
    exact mem_pairClass.mpr (Or.inl (Relation.EqvGen.refl _))
  · intro h
    rcases h with h | h
    · exact pairClass_eq_of_sameBlock h
    · rw [← pairClass_apply p x]
      exact pairClass_eq_of_sameBlock h

/-- One value for each pair of maximal joined intervals. -/
noncomputable def pairClasses (p : Mate n) : Finset (Finset (Fin n)) :=
  Finset.univ.image p.pairClass

/-- The number of values in a finite sequence is bounded by one plus the
number of its changes. The specified breaks may include additional positions. -/
theorem card_image_le_breaks [DecidableEq β] {width : ℕ} (f : Fin width → β)
    (breaks : Finset (Fin width))
    (hbreak : ∀ i j : Fin width, i.val + 1 = j.val → f i ≠ f j → j ∈ breaks) :
    (Finset.univ.image f).card ≤ breaks.card + 1 := by
  classical
  by_cases hw : width = 0
  · subst width
    simp
  · let first : Fin width := ⟨0, by omega⟩
    have cover : ∀ i : Fin width, f i ∈ (insert first breaks).image f := by
      intro i
      obtain ⟨k, hk⟩ := i
      induction k with
      | zero => exact Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)
      | succ k ih =>
        let i : Fin width := ⟨k, by omega⟩
        let j : Fin width := ⟨k + 1, hk⟩
        change f j ∈ (insert first breaks).image f
        by_cases eq : f i = f j
        · rw [← eq]
          exact ih i.isLt
        · exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (hbreak i j rfl eq))
    exact (Finset.card_le_card (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact cover i)).trans (Finset.card_image_le.trans (Finset.card_insert_le ..))

/-- The renamed mate classes of the surviving positions can be read from one
half of a whole repeat or return. Each change in that half uses a distinct
newly joined cut orbit. -/
theorem surviving_pairClasses_le_three {p : Mate n} {q : Mate m} (e : Fin m ↪ Fin n)
    (ordered : ∀ i j, i < j → e i < e j) (commute : ∀ i, p (e i) = e (q i))
    {a b len : ℕ}
    (coverage : ∀ x : Fin n, (∃ i, e i = x) ↔
      ¬ (a ≤ x.val ∧ x.val < a + len) ∧ ¬ (b ≤ x.val ∧ x.val < b + len))
    {half : ℕ} (whole : q.Paired 0 half half) (size : m = half + half) :
    (Finset.univ.image (fun i => p.pairClass (e i))).card ≤ 3 := by
  classical
  have bound : 0 + half ≤ m := by omega
  let first := position 0 bound
  let f (i : Fin half) := p.pairClass (e (first i))
  let cuts : Finset (Fin m × Fin m) := Finset.univ.filter (fun c =>
    c.1 < c.2 ∧ Adjacent c.1 c.2 ∧ ¬ Adjacent (e c.1) (e c.2))
  let reps : Finset (Fin m × Fin m) := Finset.univ.filter (fun c =>
    c.1 < c.2 ∧ q.Joined c.1 c.2 ∧ c.2.val < half ∧ ¬ p.Joined (e c.1) (e c.2))
  have cutsBound : cuts.card ≤ 2 :=
    new_cuts_le_two e ordered a (a + len) b (b + len) coverage cuts
      (fun c hc => (Finset.mem_filter.mp hc).2)
  have repsBound : reps.card ≤ cuts.card := by
    apply new_join_pairs_le_new_cuts e commute cuts reps
    · intro c hc hadj hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hadj, hnot⟩
    · intro c hc
      obtain ⟨co, cj, ch, cn⟩ := (Finset.mem_filter.mp hc).2
      refine ⟨co, cj, cn, fun h => ?_⟩
      have image_right (i : Fin m) (hi : i.val < half) : half ≤ (q i).val :=
        ((whole.mate_mem_iff i).mpr (by omega)).1
      have h₂ := image_right c.2 ch
      have h₁ := image_right c.1 (by change c.1.val < c.2.val at co; omega)
      have hm := (Finset.mem_filter.mp h).2.2.2.1
      unfold mateCut at hm
      split at hm <;> (dsimp at hm; omega)
  let breaks : Finset (Fin half) := Finset.univ.filter (fun j =>
    ∃ c ∈ reps, c.2 = first j)
  have breaksBound : breaks.card ≤ reps.card := by
    let toOffset (c : Fin m × Fin m) : Fin half :=
      ⟨if c.2.val < half then c.2.val else 0, by split <;> first | assumption | exact whole.positive⟩
    have subset : breaks ⊆ reps.image toOffset := by
      intro j hj
      obtain ⟨c, hc, eq⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
      apply Fin.ext
      simp [toOffset, eq, first, j.isLt]
    exact (Finset.card_le_card subset).trans Finset.card_image_le
  have changes : ∀ i j : Fin half, i.val + 1 = j.val → f i ≠ f j → j ∈ breaks := by
    intro i j step ne
    have ord : first i < first j := by change 0 + i.val < 0 + j.val; omega
    have joined : q.Joined (first i) (first j) :=
      joined_of_sameBlock_step (whole.sameBlock i j) (by simp [first, step])
    have lost : ¬ p.Joined (e (first i)) (e (first j)) :=
      fun h => ne (pairClass_eq_of_sameBlock (Relation.EqvGen.rel _ _ h))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (first i, first j), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ord, joined, by simpa only [first, position_val, Nat.zero_add] using j.isLt, lost⟩
  have all : Finset.univ.image (fun i => p.pairClass (e i)) ⊆ Finset.univ.image f := by
    intro c hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
    by_cases hi : i.val < half
    · exact Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, by
          change p.pairClass (e (first ⟨i.val, hi⟩)) = p.pairClass (e i)
          rw [show first ⟨i.val, hi⟩ = i from Fin.ext (by simp [first])]⟩
    · have right : half ≤ i.val ∧ i.val < half + half := by have := i.isLt; omega
      have left := (whole.mate_mem_iff' i).mpr right
      refine Finset.mem_image.mpr ⟨⟨(q i).val, by omega⟩, Finset.mem_univ _, ?_⟩
      change p.pairClass (e (first _)) = p.pairClass (e i)
      rw [show first ⟨(q i).val, by omega⟩ = q i from Fin.ext (by simp [first]), ← commute,
        pairClass_apply]
  have h := (Finset.card_le_card all).trans (card_image_le_breaks f breaks changes)
  omega

end Mate

/-- A whole word pattern is a paired pattern covering the word. -/
theorem paired_of_wholePattern {word : List α} {p : Mate word.length} (real : p.Realizes word)
    (h : WholePattern word) : ∃ half, p.Paired 0 half half ∧ word.length = half + half := by
  obtain ⟨xs, hn, hw⟩ := h
  refine ⟨xs.length, ?_⟩
  rcases hw with hw | hw
  · have h := paired_of_factors (u := []) (v := []) (z := []) (second := xs) real hn
      (Or.inl rfl) (by simpa using hw)
    exact ⟨by simpa using h, by simp [hw]⟩
  · have h := paired_of_factors (u := []) (v := []) (z := []) (second := xs.reverse) real hn
      (Or.inr rfl) (by simpa using hw)
    exact ⟨by simpa using h, by simp [hw]⟩

/-- Every double-occurrence word of pattern recurrence index two has at most
four pairs of maximal repeat or return intervals. -/
theorem indexTwo_pairClasses_le_four [DecidableEq α] {word : List α}
    (twice : OccursTwice word) {p : Mate word.length} (real : p.Realizes word)
    (idx : IndexTwo word) : p.pairClasses.card ≤ 4 := by
  classical
  obtain ⟨-, a, b, len, maximal, reduction⟩ := (indexTwo_iff_maximal_pair real).mp idx
  let keep : α → Bool := fun x => decide (x ∉ slice word a len)
  let rest := word.filter keep
  obtain ⟨q, realRest⟩ := Mate.exists_realizing_mate (occursTwice_filter twice keep)
  obtain ⟨e, inc, image, get⟩ := filter_positions word keep
  obtain ⟨half, whole, length⟩ := paired_of_wholePattern realRest (reduces_nil_iff.mp reduction)
  have coverage (x : Fin word.length) : (∃ i, e i = x) ↔
      ¬ (a ≤ x.val ∧ x.val < a + len) ∧ ¬ (b ≤ x.val ∧ x.val < b + len) := by
    rw [image x]
    change decide (word.get x ∉ slice word a len) = true ↔ _
    rw [decide_eq_true_eq, paired_mem_first_iff real maximal.1, not_or]
  have bound := Mate.surviving_pairClasses_le_three e inc
    (realizing_mates_commute real realRest e get) coverage whole length
  let head : Fin word.length := ⟨a, by
    have := maximal.1.positive
    have := maximal.1.separated
    have := maximal.1.bounded
    omega⟩
  have cover : p.pairClasses ⊆
      insert (p.pairClass head) (Finset.univ.image (fun i => p.pairClass (e i))) := by
    intro c hc
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc
    by_cases part : (a ≤ x.val ∧ x.val < a + len) ∨ (b ≤ x.val ∧ x.val < b + len)
    · obtain ⟨first, hfirst, hclass⟩ := maximal.mem_iff x
      have eq : first = head := Fin.ext (hfirst.trans (by rfl))
      have h := Mate.pairClass_eq_iff.mpr (hclass.mp part)
      rw [eq] at h
      rw [← h]
      exact Finset.mem_insert_self ..
    · obtain ⟨i, hi⟩ := (coverage x).mpr (not_or.mp part)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg p.pairClass hi⟩)
  have h := (Finset.card_le_card cover).trans (Finset.card_insert_le ..)
  omega

end DoubleOccurrence
