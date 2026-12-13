/- GID: D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/Parity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/Parity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An odd alternating-parity selection has constant induced indegree in the parity tournament. -/

import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Sort

/-! In the tournament for Sikora–Kuc Question 9.2(c), every increasing
odd-length selection with alternating vertex parities induces a regular
subtournament. The lower-bound construction uses this fact on partial sums. -/

namespace EqualIndegreeParity.Parity

/-- Arc from the smaller label to the larger for equal parities, and from the
larger to the smaller for unequal parities. -/
def tournament (n : ℕ) : Digraph (Fin n) where
  Adj u v := (u < v ∧ u.val % 2 = v.val % 2) ∨ (v < u ∧ u.val % 2 ≠ v.val % 2)

instance (n : ℕ) : DecidableRel (tournament n).Adj := fun u v =>
  inferInstanceAs (Decidable
    ((u < v ∧ u.val % 2 = v.val % 2) ∨ (v < u ∧ u.val % 2 ≠ v.val % 2)))

variable {n k m : ℕ}

/-- The indegree in the induced subtournament on the selected vertices. -/
def inducedIndegree (s : Finset (Fin n)) (v : Fin n) : ℕ :=
  (s.filter fun u => (tournament n).Adj u v).card

/-- Consecutive selected vertices have opposite parity. The first vertex can
have either parity. -/
def AlternatingParity (f : Fin (m + 1) → Fin n) : Prop :=
  ∀ j : Fin m, (f j.castSucc).val % 2 ≠ (f j.succ).val % 2

private theorem parity_eq_iff_index_parity_eq {f : Fin (m + 1) → Fin n}
    (halt : AlternatingParity f) (i j : Fin (m + 1)) :
    (f i).val % 2 = (f j).val % 2 ↔ i.val % 2 = j.val % 2 := by
  have phase : ∀ (a : ℕ) (ha : a < m + 1),
      (f ⟨a, ha⟩).val % 2 = (f 0).val % 2 ↔ a % 2 = 0 := by
    intro a
    induction a with
    | zero =>
      intro ha
      simp
    | succ a ih =>
      intro ha
      have ha' : a < m := by omega
      have hprev := ih (show a < m + 1 by omega)
      have hstep := halt ⟨a, ha'⟩
      change (f ⟨a, by omega⟩).val % 2 ≠ (f ⟨a + 1, ha⟩).val % 2 at hstep
      omega
  have hi := phase i.val i.isLt
  have hj := phase j.val j.isLt
  change (f i).val % 2 = (f 0).val % 2 ↔ i.val % 2 = 0 at hi
  change (f j).val % 2 = (f 0).val % 2 ↔ j.val % 2 = 0 at hj
  omega

-- Earlier indices have the form 2t + i % 2.
private theorem earlier_index_count (i : Fin (2 * k + 1)) :
    (Finset.univ.filter fun j : Fin (2 * k + 1) =>
      j < i ∧ j.val % 2 = i.val % 2).card = i.val / 2 := by
  rw [← Finset.card_range (i.val / 2)]
  refine Finset.card_bij (fun j _ => j.val / 2) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.lt_def] at hj ⊢
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha hb
    apply Fin.ext
    omega
  · intro t ht
    rw [Finset.mem_range] at ht
    have hi := i.isLt
    refine ⟨⟨2 * t + i.val % 2, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      constructor <;> omega
    · change (2 * t + i.val % 2) / 2 = t
      omega

-- Later indices of opposite parity have the form i + 1 + 2t.
private theorem later_index_count (i : Fin (2 * k + 1)) :
    (Finset.univ.filter fun j : Fin (2 * k + 1) =>
      i < j ∧ j.val % 2 ≠ i.val % 2).card = k - i.val / 2 := by
  rw [← Finset.card_range (k - i.val / 2)]
  refine Finset.card_bij (fun j _ => (j.val - (i.val + 1)) / 2) ?_ ?_ ?_
  · intro j hj
    have hj' := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.lt_def] at hj ⊢
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha hb
    apply Fin.ext
    omega
  · intro t ht
    rw [Finset.mem_range] at ht
    have hi := i.isLt
    refine ⟨⟨i.val + 1 + 2 * t, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      constructor <;> omega
    · change (i.val + 1 + 2 * t - (i.val + 1)) / 2 = t
      omega

private theorem card_selected_filter (f : Fin m ↪o Fin n)
    (p : Fin n → Prop) [DecidablePred p] (q : Fin m → Prop) [DecidablePred q]
    (hf : ∀ j, p (f j) ↔ q j) :
    ((Finset.univ.map f.toEmbedding).filter p).card = (Finset.univ.filter q).card := by
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext j
  simp [hf j]

/-- The incoming neighbors split into the earlier vertices with the same
parity and the later vertices with opposite parity. -/
private theorem inducedIndegree_split_of_alternating (f : Fin (2 * k + 1) ↪o Fin n)
    (halt : AlternatingParity f) (i : Fin (2 * k + 1)) :
    let selected := Finset.univ.map f.toEmbedding
    let earlier := selected.filter fun v => v < f i ∧ v.val % 2 = (f i).val % 2
    let later := selected.filter fun v => f i < v ∧ v.val % 2 ≠ (f i).val % 2
    earlier.card = i.val / 2 ∧
      later.card = k - i.val / 2 ∧
      inducedIndegree selected (f i) = earlier.card + later.card := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [card_selected_filter f _ (fun j => j < i ∧ j.val % 2 = i.val % 2)]
    · exact earlier_index_count i
    · intro j
      simp only [f.lt_iff_lt, parity_eq_iff_index_parity_eq halt j i]
  · rw [card_selected_filter f _ (fun j => i < j ∧ j.val % 2 ≠ i.val % 2)]
    · exact later_index_count i
    · intro j
      simp only [f.lt_iff_lt, ne_eq, parity_eq_iff_index_parity_eq halt j i]
  · rw [← Finset.card_union_of_disjoint]
    · unfold inducedIndegree
      apply congrArg Finset.card
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      simp only [tournament]
      tauto
    · rw [Finset.disjoint_left]
      intro v hv hw
      exact (Finset.mem_filter.1 hv).2.1.asymm (Finset.mem_filter.1 hw).2.1

private theorem inducedIndegree_eq_of_alternating (f : Fin (2 * k + 1) ↪o Fin n)
    (halt : AlternatingParity f) (i : Fin (2 * k + 1)) :
    inducedIndegree (Finset.univ.map f.toEmbedding) (f i) = k := by
  obtain ⟨hearlier, hlater, htotal⟩ := inducedIndegree_split_of_alternating f halt i
  rw [htotal, hearlier, hlater]
  have hi := i.isLt
  omega

/-- An odd-sized selected set with alternating parity in sorted order is
regular. -/
theorem regular_of_sorted_alternating {s : Finset (Fin n)} (hs : s.card = 2 * k + 1)
    (halt : AlternatingParity (s.orderEmbOfFin hs)) :
    ∀ v ∈ s, inducedIndegree s v = k := by
  intro v hv
  have hmem : v ∈ Finset.univ.map (s.orderEmbOfFin hs).toEmbedding := by
    simpa only [Finset.map_orderEmbOfFin_univ] using hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hmem
  change inducedIndegree s (s.orderEmbOfFin hs i) = k
  simpa only [Finset.map_orderEmbOfFin_univ] using
    inducedIndegree_eq_of_alternating (s.orderEmbOfFin hs) halt i

end EqualIndegreeParity.Parity
