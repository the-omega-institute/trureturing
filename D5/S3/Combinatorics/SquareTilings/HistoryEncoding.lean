/- GID: D5/S3/Combinatorics/SquareTilings/HistoryEncoding
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop history encoding for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.HistoryMatching

/-! Develop history encoding for the enumeration of square tilings of the binary cube. -/

namespace GKW

namespace GKWSquareStage

variable {n : ℕ} {V : Type*} [DecidableEq V]

noncomputable def taggedHistory (vertices : Fin n → Finset V)
    (select : Finset V → Finset (Fin n) → Finset (Fin n)) :
    Finset V → List (Finset (Fin n)) → Finset (ℕ × Fin n)
  | _, [] => ∅
  | alive, choice :: tail =>
    ({tail.length} : Finset ℕ) ×ˢ select alive choice ∪
      taggedHistory vertices select (updateAlive vertices alive choice) tail

theorem taggedHistory_lt_length (vertices : Fin n → Finset V)
    (select : Finset V → Finset (Fin n) → Finset (Fin n))
    (alive : Finset V) (history : List (Finset (Fin n))) {pair : ℕ × Fin n}
    (h : pair ∈ taggedHistory vertices select alive history) : pair.1 < history.length := by
  induction history generalizing alive with
  | nil => simp [taggedHistory] at h
  | cons choice tail ih =>
    rcases Finset.mem_union.mp h with head | rest
    · have he := Finset.mem_singleton.mp (Finset.mem_product.mp head).1
      simp [he]
    · exact lt_trans (ih _ rest) (Nat.lt_succ_self _)

theorem taggedHistory_head_iff (vertices : Fin n → Finset V)
    (select : Finset V → Finset (Fin n) → Finset (Fin n))
    (alive : Finset V) (choice : Finset (Fin n)) (tail : List (Finset (Fin n))) (edge : Fin n) :
    (tail.length, edge) ∈ taggedHistory vertices select alive (choice :: tail) ↔
      edge ∈ select alive choice := by
  simp only [taggedHistory, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, true_and]
  exact or_iff_left (fun hm => lt_irrefl _ (taggedHistory_lt_length vertices select _ tail hm))

private theorem taggedHistory_tail (vertices : Fin n → Finset V)
    (select : Finset V → Finset (Fin n) → Finset (Fin n))
    (alive : Finset V) (choice : Finset (Fin n)) (tail : List (Finset (Fin n))) :
    (taggedHistory vertices select alive (choice :: tail)).filter (fun pair => pair.1 < tail.length) =
      taggedHistory vertices select (updateAlive vertices alive choice) tail := by
  ext pair
  simp only [taggedHistory, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hFirst, _⟩ | ht, hlt⟩
    · exact (lt_irrefl _ (hFirst ▸ hlt)).elim
    · exact ht
  · intro ht
    exact ⟨Or.inr ht, taggedHistory_lt_length vertices select _ tail ht⟩

noncomputable def discardedStep (vertices : Fin n → Finset V)
    (alive : Finset V) (choice : Finset (Fin n)) : Finset (Fin n) :=
  choice \ retainedStep vertices alive choice

theorem taggedHistory_encode_injective (vertices : Fin n → Finset V)
    (alive : Finset V) (left right : List (Finset (Fin n)))
    (hLen : left.length = right.length)
    (hRet : taggedHistory vertices (retainedStep vertices) alive left =
      taggedHistory vertices (retainedStep vertices) alive right)
    (hLost : taggedHistory vertices (discardedStep vertices) alive left =
      taggedHistory vertices (discardedStep vertices) alive right) :
    left = right := by
  induction left generalizing right alive with
  | nil => cases right <;> simp_all
  | cons c tl ih =>
    cases right with
    | nil => simp at hLen
    | cons d tr =>
      have hEq : tl.length = tr.length := by simpa using hLen
      have headEqual (select : Finset V → Finset (Fin n) → Finset (Fin n))
          (h : taggedHistory vertices select alive (c :: tl) =
            taggedHistory vertices select alive (d :: tr)) :
          select alive c = select alive d := by
        ext edge
        rw [← taggedHistory_head_iff vertices select alive c tl edge,
          ← taggedHistory_head_iff vertices select alive d tr edge, h, hEq]
      have hC : c = d := by
        have hKeep := headEqual (retainedStep vertices) hRet
        have hDiscard := headEqual (discardedStep vertices) hLost
        calc
          c = retainedStep vertices alive c ∪ discardedStep vertices alive c := by
            exact (Finset.union_sdiff_of_subset (retainedStep_subset_choice vertices alive c)).symm
          _ = retainedStep vertices alive d ∪ discardedStep vertices alive d := by rw [hKeep, hDiscard]
          _ = d := Finset.union_sdiff_of_subset (retainedStep_subset_choice vertices alive d)
      subst d
      have tailEqual (select : Finset V → Finset (Fin n) → Finset (Fin n))
          (h : taggedHistory vertices select alive (c :: tl) =
            taggedHistory vertices select alive (c :: tr)) :
          taggedHistory vertices select (updateAlive vertices alive c) tl =
            taggedHistory vertices select (updateAlive vertices alive c) tr := by
        rw [← taggedHistory_tail vertices select alive c tl,
          ← taggedHistory_tail vertices select alive c tr, h, hEq]
      exact congrArg (List.cons c)
        (ih _ tr hEq (tailEqual (retainedStep vertices) hRet)
          (tailEqual (discardedStep vertices) hLost))

theorem taggedDiscarded_card (vertices : Fin n → Finset V) (alive : Finset V)
    (history : List (Finset (Fin n))) :
    (taggedHistory vertices (discardedStep vertices) alive history).card =
      totalDiscarded vertices alive history := by
  induction history generalizing alive with
  | nil => simp [taggedHistory, totalDiscarded]
  | cons choice tail ih =>
    have hDis :
        Disjoint (({tail.length} : Finset ℕ) ×ˢ discardedStep vertices alive choice)
          (taggedHistory vertices (discardedStep vertices) (updateAlive vertices alive choice) tail) := by
      apply Finset.disjoint_left.mpr
      intro pair hHead hTail
      have hTag := Finset.mem_singleton.mp (Finset.mem_product.mp hHead).1
      have hLt := taggedHistory_lt_length vertices (discardedStep vertices) _ tail hTail
      exact lt_irrefl _ (hTag ▸ hLt)
    rw [taggedHistory, Finset.card_union_of_disjoint hDis, Finset.card_product, Finset.card_singleton,
      one_mul, ih]
    rfl

end GKWSquareStage

end GKW
