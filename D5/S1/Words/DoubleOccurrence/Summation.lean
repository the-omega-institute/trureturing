/- GID: D5/S1/Words/DoubleOccurrence/Summation
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/Summation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Grouping by pair count and long-pair count gives the size enumeration. -/

import D5.S1.Words.DoubleOccurrence.SizeEquivalence

open scoped BigOperators

namespace DoubleOccurrence.FiniteCount

noncomputable instance acceptedFintype (b : PairIndex) : Fintype (Accepted b) := by
  classical
  exact Fintype.ofFinset ((enumerate (pairs b)).filter TypedMate.accepted).toFinset
    (fun t => by change _ ↔ t.accepted = true; simp [mem_enumerate])

def longIndex (b : PairIndex) (t : Accepted b) : Fin 5 :=
  ⟨t.val.longCount, by
    have h := t.val.longCount_le
    have hb := b.isLt
    change t.val.longCount ≤ b.val + 2 at h
    omega⟩

theorem longIndex_card (b : PairIndex) (l : Fin 5) :
    Fintype.card {t : Accepted b // longIndex b t = l} = coefficient (pairs b) l.val := by
  classical
  let e : {t : Accepted b // longIndex b t = l} ≃
      {t : TypedMate (2 * pairs b) // t ∈ acceptedOf (pairs b) l.val} :=
    { toFun := fun t => ⟨t.val.val, by
        have h := congrArg Fin.val t.property
        simp [acceptedOf, mem_enumerate, t.val.property, show t.val.val.longCount = l.val from h]⟩
      invFun := fun t => by
        have h : t.val.accepted = true ∧ t.val.longCount = l.val := by
          simpa [acceptedOf, mem_enumerate] using t.property
        exact ⟨⟨t.val, h.1⟩, Fin.ext h.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let s := (acceptedOf (pairs b) l.val).toFinset
  have hs : ∀ t, t ∈ s ↔ t ∈ acceptedOf (pairs b) l.val := fun t => List.mem_toFinset
  let inst := Fintype.ofFinset s (p := fun t => t ∈ acceptedOf (pairs b) l.val) hs
  calc
    _ = @Fintype.card _ inst := @Fintype.card_congr _ _ _ inst e
    _ = s.card := @Fintype.card_ofFinset _ _ s hs
    _ = _ := List.toFinset_card_of_nodup (acceptedOf_nodup _ _)

def total (n : ℕ) : ℕ :=
  ∑ b : PairIndex, ∑ l : Fin 5, coefficient (pairs b) l.val * ways n (pairs b) l.val

theorem sizedTemplates_card (n : ℕ) : Nat.card (SizedTemplates n) = total n := by
  classical
  let (b : PairIndex) (t : Accepted b) : Fintype (Allocation t.val n) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, total]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.card_sigma, ← Finset.sum_fiberwise _ (longIndex b)]
  apply Finset.sum_congr rfl
  intro l _
  have h (t : Accepted b) (ht : t ∈ Finset.univ.filter (fun t => longIndex b t = l)) :
      Fintype.card (Allocation t.val n) = ways n (pairs b) l.val := by
    have hl := congrArg Fin.val (Finset.mem_filter.mp ht).2
    rw [← Nat.card_eq_fintype_card, allocation_card, t.val.firsts_card,
      show t.val.longCount = l.val from hl]
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [← longIndex_card b l, Fintype.card_subtype]
  rfl

theorem sizeWord_card (n : ℕ) :
    Nat.card {w : List ℕ // OccursTwice w ∧ Leximin w ∧ IndexTwo w ∧ w.length = 2 * n} =
      total n :=
  (Nat.card_congr (sizeWordEquiv n).symm).trans (sizedTemplates_card n)

end DoubleOccurrence.FiniteCount
