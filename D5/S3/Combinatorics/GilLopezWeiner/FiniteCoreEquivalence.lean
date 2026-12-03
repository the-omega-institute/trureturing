/- GID: D5/S3/Combinatorics/GilLopezWeiner/FiniteCoreEquivalence
   generality: I
   mirror-B: D5/B/S3/Combinatorics/GilLopezWeiner/FiniteCoreEquivalence
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The marked-core bijection proves Gil–Lopez–Weiner Conjecture 1(i). -/

import D5.S3.Combinatorics.GilLopezWeiner.UnmarkedTuples
import D5.S3.Combinatorics.GilLopezWeiner.WordReconstruction
import D5.S3.Combinatorics.GilLopezWeiner.DeletionBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open MarkedSuffix Decoration


abbrev CoreSlots (a j n : ℕ) :=
  {p : SlotWords a j n // ∀ s ∈ p.val.1, NormalizedSlot.isMarked s = true}

private theorem allMarked_slotsBlocks {a lo : ℕ} (ss : List (NormalizedSlot a)) :
    allMarked (slotsBlocks lo ss) ↔ ∀ s ∈ ss, NormalizedSlot.isMarked s = true := by
  induction ss generalizing lo with
  | nil => simp [slotsBlocks, allMarked]
  | cons s ss ih =>
    simp only [slotsBlocks, allMarked, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp]
    constructor
    · intro h
      exact ⟨by rw [← s.marked_block (lo := lo)]; exact h _ (Or.inr rfl),
        (ih (lo := lo + s.span)).mp (fun b hb => h b (Or.inl hb))⟩
    · rintro ⟨hs, ht⟩ b (hb | rfl)
      · exact (ih (lo := lo + s.span)).mpr ht b hb
      · rw [s.marked_block]
        exact hs

/-- Marking every normalized slot is exactly the predicate on the counted cores. -/
noncomputable def coreSlotsEquivCountedCores {a j n : ℕ} (ha : 1 ≤ a) :
    CoreSlots a j n ≃ (countedCores a j n : Type) := by
  let e : SlotWords a j n ≃ (countedWords a j n : Type) := slotWordsEquiv ha
  let q (w : (countedWords a j n : Type)) : Prop := w.val ∈ countedCores a j n
  refine (e.subtypeEquiv (q := q) ?_).trans ?_
  · intro p
    have he : (e p).val = slotsWord p.val.1 p.val.2 := rfl
    change _ ↔ (e p).val ∈ countedCores a j n
    rw [he]
    have hword := (e p).property
    rw [he] at hword
    obtain ⟨⟨ss, trail⟩, hlen, hsize, htrail, _, _⟩ := p
    change ss.length = j at hlen
    change a + slotsSpan ss = n at hsize
    change ∀ x ∈ trail, x < a at htrail
    change (∀ s ∈ ss, NormalizedSlot.isMarked s = true) ↔ slotsWord ss trail ∈ countedCores a j n
    by_cases hj : j = 0
    · have hs : ss = [] := List.length_eq_zero_iff.mp (hlen.trans hj)
      simpa [countedCores, hs, hj] using hword
    · have hne : ss ≠ [] := by intro h; exact hj (hlen.symm.trans (by simp [h]))
      have hmem : slotsWord ss trail ∈ separatedWords a j n := by
        simpa only [he, countedWords, ite_eq_right hj] using hword
      let d : GilLopezWeiner.Decoration a n (slotsWord ss trail) :=
        hsize ▸ slotsDecoration ha ss hne trail htrail
      have hd : d.blocks = slotsBlocks a ss ∧ d.factors = slotsFactors a ss := by
        unfold d
        cases hsize
        exact ⟨rfl, rfl⟩
      simp only [countedCores, ite_eq_right hj, coreWords, Finset.mem_filter, hmem, true_and]
      rw [← allMarked_slotsBlocks (lo := a), ← hd.1]
      exact ⟨fun hm => ⟨d, by rw [hd.2, slotsFactors_length, hlen], hm⟩,
        fun ⟨d', _, hm⟩ => decoration_unique d' d ▸ hm⟩
  · have hsub {w : List ℕ} (hw : w ∈ countedCores a j n) : w ∈ countedWords a j n := by
      by_cases hj : j = 0
      · simpa [countedCores, hj] using hw
      · simp only [countedCores, hj, ite_false, coreWords, Finset.mem_filter] at hw
        simpa [countedWords, hj] using hw.1
    exact {
      toFun := fun w => ⟨w.val.val, w.property⟩
      invFun := fun w => ⟨⟨w.val, hsub w.property⟩, w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }

private abbrev SlotSplit (a k j : ℕ) := SlotData (@NormalizedSlot.isMarked a) k j

private abbrev Splits (a k j n : ℕ) :=
  {p : SlotSplit a k j × List ℕ //
    a + slotsSpan p.1.2.1.val + slotsSpan p.1.2.2.val = n ∧
    (∀ x ∈ p.2, x < a) ∧
    (slotsLows p.1.2.1.val ++ p.2).Perm (List.range' 1 (a - 1)) ∧
    ¬ Has1324 (slotsWord p.1.2.1.val p.2)}

private def markIndex {a k n : ℕ} (p : SlotWords a k n) : Fin (k + 1) :=
  ⟨(p.val.1.filter NormalizedSlot.isMarked).length, by
    have h := List.length_filter_le (p := @NormalizedSlot.isMarked a) (l := p.val.1)
    rw [p.property.1] at h
    omega⟩

private def splitCore {a k n : ℕ} (ha : 1 ≤ a) (j : Fin (k + 1)) :
    {p : SlotWords a k n // markIndex p = j} ≃ Splits a k j.val n := by
  let e := (slotEquiv (@NormalizedSlot.isMarked a) k j.val).prodCongr (Equiv.refl (List ℕ))
  let p (u : {ss : List (NormalizedSlot a) //
      ss.length = k ∧ (ss.filter NormalizedSlot.isMarked).length = j.val} × List ℕ) : Prop :=
    a + slotsSpan u.1.val = n ∧ (∀ x ∈ u.2, x < a) ∧
    (slotsLows u.1.val ++ u.2).Perm (List.range' 1 (a - 1)) ∧
    ¬ Has1324 (slotsWord u.1.val u.2)
  refine Equiv.trans ?_ (e.subtypeEquiv (p := p) ?_)
  · exact {
      toFun := fun x =>
        ⟨(⟨x.val.val.1, x.val.property.1, congrArg Fin.val x.property⟩, x.val.val.2),
          x.val.property.2⟩
      invFun := fun x =>
        ⟨⟨(x.val.1.val, x.val.2), x.val.1.property.1, x.property⟩,
          Fin.ext x.val.1.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  · rintro ⟨⟨ss, _⟩, trail⟩
    change (_ ∧ _ ∧ _ ∧ _) ↔
      (a + slotsSpan (ss.filter NormalizedSlot.isMarked) + slotsSpan (ss.filter (!NormalizedSlot.isMarked ·)) = n ∧
        (∀ x ∈ trail, x < a) ∧
        (slotsLows (ss.filter NormalizedSlot.isMarked) ++ trail).Perm (List.range' 1 (a - 1)) ∧
        ¬ Has1324 (slotsWord (ss.filter NormalizedSlot.isMarked) trail))
    have hs : slotsSpan ss =
        slotsSpan (ss.filter NormalizedSlot.isMarked) + slotsSpan (ss.filter (!NormalizedSlot.isMarked ·)) :=
      partition_weight NormalizedSlot.isMarked NormalizedSlot.span ss
    change (a + slotsSpan ss = n ∧ (∀ x ∈ trail, x < a) ∧
        (slotsLows ss ++ trail).Perm (List.range' 1 (a - 1)) ∧
        ¬ Has1324 (slotsWord ss trail)) ↔ _
    rw [slotsLows_filter_marked, hs, Nat.add_assoc]
    refine and_congr_right fun _ => and_congr_right fun ht => and_congr_right fun _ => ?_
    exact slotsWord_avoid_retain ha ss trail ht

private def splitByLength {a k j n : ℕ} :
    Splits a k j n ≃ Slots k j × (Σ d : Fin (n + 1),
      {ss : List (NormalizedSlot a) // ss.length = k - j ∧ slotsSpan ss = d.val ∧
        ∀ s ∈ ss, NormalizedSlot.isMarked s = false} × CoreSlots a j (n - d.val)) where
  toFun z := by
    obtain ⟨⟨⟨mask, ⟨core, hj, hc⟩, ⟨free, hk, hf⟩⟩, trail⟩, hsize, ht, hp, hav⟩ := z
    change a + slotsSpan core + slotsSpan free = n at hsize
    refine (mask, ⟨⟨slotsSpan free, by omega⟩, ⟨free, hk, rfl, hf⟩,
      ⟨⟨(core, trail), hj, ?_, ht, hp, hav⟩, hc⟩⟩)
    change a + slotsSpan core = n - slotsSpan free
    omega
  invFun z := by
    obtain ⟨mask, ⟨d, ⟨free, hk, hd, hf⟩, ⟨⟨⟨core, trail⟩, hj, hn, ht, hp, hav⟩, hc⟩⟩⟩ := z
    have hle := Nat.le_of_lt_succ d.isLt
    change a + slotsSpan core = n - d.val at hn
    refine ⟨((mask, ⟨core, hj, hc⟩, ⟨free, hk, hf⟩), trail), ?_, ht, hp, hav⟩
    change a + slotsSpan core + slotsSpan free = n
    omega
  left_inv := by
    rintro ⟨⟨⟨mask, ⟨core, hj, hc⟩, ⟨free, hk, hf⟩⟩, trail⟩, hn, ht, hp, ha⟩
    rfl
  right_inv := by
    rintro ⟨mask, ⟨⟨d, hlt⟩, ⟨free, hk, hd, hf⟩, ⟨⟨⟨core, trail⟩, hj, hn, ht, hp, ha⟩, hc⟩⟩⟩
    change slotsSpan free = d at hd
    subst d
    rfl

/-- The exact enumeration contract, with the complementary core degree n - d. -/
noncomputable def countedWordsEquivCoreAndUnmarked (a k n : ℕ) (ha : 1 ≤ a) :
    (countedWords a k n : Type) ≃ CoreAndUnmarked a k n :=
  (slotWordsEquiv ha).symm.trans <|
    (Equiv.sigmaFiberEquiv markIndex).symm.trans <|
      Equiv.sigmaCongrRight fun j =>
        (splitCore ha j).trans <| splitByLength.trans <|
          (slotsEquivMarkedPositions k j.val).prodCongr <|
            Equiv.sigmaCongrRight fun d =>
              (unmarkedTupleEquiv a (k - j.val) d.val).prodCongr (coreSlotsEquivCountedCores ha)

theorem gilLopezWeinerConjectureOne : ConjectureOne :=
  conjectureOne_of_equiv countedWordsEquivCoreAndUnmarked


end GilLopezWeiner
