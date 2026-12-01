/- GID: D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Fin]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.literalClaim; result=D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.literal_q94_false; claim=D5/S3/Combinatorics/Partitions/OddBlocks/CarrierBridge.literalClaim
   digest: The odd-partition bijection supplies the decorated fixed pairs of Corollary 4.7. -/

import D5.S3.Combinatorics.Partitions.OddBlocks.PartitionInvolution
import D5.S3.Combinatorics.Partitions.OddBlocks.FiberBijection
import Mathlib.Data.Fintype.Fin

/-! # The odd-partition bijection supplies the decorated fixed pairs of Corollary 4.7

Ehrenborg, Happ, Hedmark and Hettle, *Box polynomials and the excedance
matrix*, Questions 9.4 and 9.5, https://arxiv.org/abs/1708.09804v1.
Labels start at zero in Lean. Adding one recovers the paper's labels.

The constructive basis is the parity-preserving relabeling, its transport of
the corrected bijection to fixed pairs, and the inhabited printed target for
odd excess. The literal negation uses the explicit one-block target and
the empty odd-block source at one excess label.
-/

namespace D5.S3.Combinatorics.Partitions.OddBlocks.Bridge

open Finset
open scoped BigOperators

private def lowerBlock {n : ℕ} (A : Finset ℕ) : Finset (Fin n) :=
  univ.filter fun a => a.val ∈ A

@[simp] private theorem mem_lowerBlock {n : ℕ} {A : Finset ℕ} {a : Fin n} :
    a ∈ lowerBlock A ↔ a.val ∈ A := by simp [lowerBlock]

@[simp] private theorem lowerBlock_map {n : ℕ} (A : Finset (Fin n)) :
    lowerBlock (A.map Fin.valEmbedding) = A := by
  ext a
  exact mem_lowerBlock.trans (mem_map' Fin.valEmbedding)

private theorem map_lowerBlock {n : ℕ} {A : Finset ℕ} (hA : A ⊆ range n) :
    (lowerBlock (n := n) A).map Fin.valEmbedding = A := by
  ext a
  constructor
  · rintro (ha : a ∈ (lowerBlock (n := n) A).map Fin.valEmbedding)
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    exact mem_lowerBlock.mp hb
  · intro ha
    exact mem_map.mpr ⟨⟨a, mem_range.mp (hA ha)⟩, mem_lowerBlock.mpr ha, rfl⟩

private abbrev FinGround (n : ℕ) := Finpartition (univ : Finset (Fin n))
private abbrev NatGround (n : ℕ) := Finpartition (range n)

private abbrev blockEmbedding (n : ℕ) : Finset (Fin n) ↪ Finset ℕ :=
  (mapEmbedding Fin.valEmbedding).toEmbedding

private def toRange {n : ℕ} (P : FinGround n) : NatGround n := by
  let embed := blockEmbedding n
  refine Finpartition.ofExistsUnique (P.parts.map embed) ?_ ?_ ?_
  · intro B hB
    obtain ⟨A, _, rfl⟩ := mem_map.mp hB
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ]
    exact map_subset_map.mpr (subset_univ A)
  · intro b hb
    let a : Fin n := ⟨b, mem_range.mp hb⟩
    obtain ⟨A, ⟨hA, ha⟩, huniq⟩ := P.existsUnique_mem (mem_univ a)
    refine ⟨embed A, ⟨mem_map_of_mem _ hA, (mem_map' Fin.valEmbedding).mpr ha⟩, ?_⟩
    intro B hB
    obtain ⟨C, hC, rfl⟩ := mem_map.mp hB.1
    exact congrArg embed (huniq C ⟨hC, (mem_map' Fin.valEmbedding).mp hB.2⟩)
  · intro h
    obtain ⟨A, hA, h⟩ := mem_map.mp h
    exact P.empty_notMem_parts ((map_eq_empty.mp h) ▸ hA)

private def toFin {n : ℕ} (P : NatGround n) : FinGround n :=
  Finpartition.ofExistsUnique (P.parts.image lowerBlock) (fun _ _ => subset_univ _) (by
    intro a _
    obtain ⟨A, ⟨hA, ha⟩, huniq⟩ := P.existsUnique_mem (mem_range.mpr a.isLt)
    refine ⟨lowerBlock A, ⟨mem_image_of_mem _ hA, mem_lowerBlock.mpr ha⟩, ?_⟩
    intro B hB
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hB.1
    exact congrArg lowerBlock (huniq C ⟨hC, mem_lowerBlock.mp hB.2⟩)) (by
    intro h
    obtain ⟨A, hA, h⟩ := mem_image.mp h
    have hzero : A = ∅ := by
      rw [← map_lowerBlock (P.subset hA), h, map_empty]
    exact P.empty_notMem_parts (hzero ▸ hA))

/-- Relabel each block using the value of its `Fin` labels. The inverse
recovers the bounded labels in each block. -/
private def groundEquiv (n : ℕ) : FinGround n ≃ NatGround n where
  toFun := toRange
  invFun := toFin
  left_inv P := by
    apply Finpartition.ext
    ext A
    change A ∈ (P.parts.map (blockEmbedding n)).image lowerBlock ↔ A ∈ P.parts
    simp [mem_image, mem_map]
  right_inv P := by
    apply Finpartition.ext
    ext A
    change A ∈ (P.parts.image lowerBlock).map (blockEmbedding n) ↔ A ∈ P.parts
    constructor
    · intro h
      obtain ⟨B, hB, rfl⟩ := mem_map.mp h
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hB
      change (lowerBlock (n := n) C).map Fin.valEmbedding ∈ P.parts
      rwa [map_lowerBlock (P.subset hC)]
    · intro h
      exact mem_map.mpr ⟨lowerBlock A, mem_image_of_mem _ h, map_lowerBlock (P.subset h)⟩

private theorem groundEquiv_parts {n : ℕ} (P : FinGround n) :
    ((groundEquiv n) P).parts = P.parts.map (blockEmbedding n) := rfl

private theorem groundEquiv_card {n : ℕ} (P : FinGround n) :
    ((groundEquiv n) P).parts.card = P.parts.card := card_map _

/-- The sources agree under relabeling, with the size of each block preserved. -/
def sourceEquiv (r m : ℕ) : Cuts.OddPartitions r m ≃ Fibers.Source m r where
  toFun P := ⟨groundEquiv (m + 2 * r) P.val.val,
    (groundEquiv_card P.val.val).trans P.val.property, by
      intro B hB
      rw [groundEquiv_parts] at hB
      obtain ⟨A, hA, rfl⟩ := mem_map.mp hB
      change (A.map Fin.valEmbedding).card % 2 = 1
      simpa only [card_map] using P.property A hA⟩
  invFun Q := by
    let P := (groundEquiv (m + 2 * r)).symm Q.val
    have he : groundEquiv (m + 2 * r) P = Q.val := Equiv.apply_symm_apply _ _
    refine ⟨⟨P, ?_⟩, ?_⟩
    · rw [← groundEquiv_card P, he]
      exact Q.property.1
    · intro A hA
      have hm : A.map Fin.valEmbedding ∈ Q.val.parts := by
        rw [← he, groundEquiv_parts]
        exact mem_map_of_mem (blockEmbedding (m + 2 * r)) hA
      simpa only [card_map] using Q.property.2 _ hm
  left_inv P := Subtype.ext (Subtype.ext (Equiv.symm_apply_apply _ P.val.val))
  right_inv Q := Subtype.ext (Equiv.apply_symm_apply _ Q.val)

private theorem range_minimum {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    (A.map Fin.valEmbedding).min' (hA.map (f := Fin.valEmbedding)) = (A.min' hA).val := by
  apply le_antisymm
  · exact min'_le _ _ (mem_map_of_mem _ (min'_mem A hA))
  · obtain ⟨a, ha, he⟩ := mem_map.mp (min'_mem _ (hA.map (f := Fin.valEmbedding)))
    rw [← he]
    exact min'_le _ _ ha

private theorem minima_range_iff {r m : ℕ} (P : Cuts.Partition r m)
    (a : Fin (m + r)) :
    a ∈ Set.range (Cuts.minima P) ↔
      ∃ A, ∃ hA : A ∈ P.val.parts, A.min' (P.val.nonempty_of_mem_parts hA) = a := by
  rw [Cuts.minima, range_orderEmbOfFin]
  change a ∈ (P.val.parts.attach.image (fun A : P.val.parts =>
    A.val.min' (P.val.nonempty_of_mem_parts A.property))) ↔ _
  simp only [mem_image, mem_attach, true_and]
  exact ⟨fun ⟨A, h⟩ => ⟨A.val, A.property, h⟩, fun ⟨A, hA, h⟩ => ⟨⟨A, hA⟩, h⟩⟩

private theorem range_minima_iff {r m : ℕ} (P : Cuts.Partition r m)
    (a : ℕ) :
    (∃ i : Fin r, (Cuts.minima P i).val = a) ↔
      ∃ A, ∃ hA : A ∈ ((groundEquiv (m + r)) P.val).parts,
        A.min' (((groundEquiv (m + r)) P.val).nonempty_of_mem_parts hA) = a := by
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨A, hA, h⟩ := (minima_range_iff P _).mp (Set.mem_range_self i)
    refine ⟨A.map Fin.valEmbedding, mem_map_of_mem (blockEmbedding (m + r)) hA, ?_⟩
    rw [range_minimum A (P.val.nonempty_of_mem_parts hA), h]
  · rintro ⟨B, hB, h⟩
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hB
    obtain ⟨i, hi⟩ := (minima_range_iff P _).mpr
      ⟨A, hA, rfl⟩
    refine ⟨i, (congrArg Fin.val hi).trans ?_⟩
    exact (range_minimum A (P.val.nonempty_of_mem_parts hA)).symm.trans h

private theorem range_blockIndex {r m : ℕ} (P : Cuts.Partition r m) (i : Fin r) :
    Fibers.blockIndex ((groundEquiv (m + r)) P.val)
      (Cuts.minima P i).val = i.val := by
  let Q := (groundEquiv (m + r)) P.val
  let lo (j : Fin r) := (Cuts.minima P j).val
  have hlt (j k : Fin r) : lo j < lo k ↔ j < k :=
    (Cuts.minima P).lt_iff_lt
  have hmin (j : Fin r) : ∃ B, ∃ hB : B ∈ Q.parts,
      B.min' (Q.nonempty_of_mem_parts hB) = lo j :=
    (range_minima_iff P _).mp ⟨j, rfl⟩
  have hpart (j : Fin r) : ∃ h : Q.part (lo j) ∈ Q.parts,
      (Q.part (lo j)).min' (Q.nonempty_of_mem_parts h) = lo j := by
    obtain ⟨B, hB, he⟩ := hmin j
    have hp : Q.part (lo j) = B := by
      rw [← he]
      exact Q.part_eq_of_mem hB (min'_mem _ _)
    rw [hp]
    exact ⟨hB, he⟩
  change (Q.parts.filter (fun B => (B.filter (· < lo i)).Nonempty)).card = i.val
  rw [← Fin.card_Iio i]
  symm
  apply card_nbij (fun j => Q.part (lo j))
  · intro j hj
    obtain ⟨h, he⟩ := hpart j
    refine mem_filter.mpr ⟨h, (Fibers.beforeMin_iff (Q.nonempty_of_mem_parts h) _).mpr ?_⟩
    rw [he]
    exact (hlt j i).mpr (mem_Iio.mp hj)
  · intro j _ k _ h
    obtain ⟨hj, ej⟩ := hpart j
    obtain ⟨hk, ek⟩ := hpart k
    have hval : lo j = lo k := by
      rw [← ej, ← ek]
      congr
    exact (Cuts.minima P).injective (Fin.ext hval)
  · intro B hB
    obtain ⟨hB, hsmall⟩ := mem_filter.mp hB
    obtain ⟨j, hj⟩ := (range_minima_iff P _).mpr ⟨B, hB, rfl⟩
    refine ⟨j, mem_Iio.mpr ((hlt j i).mp ?_), ?_⟩
    · rw [show lo j = _ from hj]
      exact (Fibers.beforeMin_iff (Q.nonempty_of_mem_parts hB) _).mp hsmall
    · change Q.part (lo j) = B
      rw [show lo j = _ from hj]
      exact Q.part_eq_of_mem hB (min'_mem _ _)

/-- Relabeling preserves the entire minima condition, including the common
one-based shift of both a minimum and its rank. -/
theorem minimumParity_iff {r m : ℕ} (P : Cuts.Partition r m) :
    Cuts.MinimumParity P ↔
      Fibers.MinimumParity ((groundEquiv (m + r)) P.val) := by
  constructor
  · intro h A hA
    obtain ⟨i, hi⟩ := (range_minima_iff P _).mpr ⟨A, hA, rfl⟩
    rw [← hi, range_blockIndex]
    have hh := h i
    omega
  · intro h i
    obtain ⟨A, hA, he⟩ := (range_minima_iff P _).mp ⟨i, rfl⟩
    have hh := h A hA
    rw [he, range_blockIndex] at hh
    omega

def partitionEquiv (r m : ℕ) : Cuts.Partition r m ≃
    {P : NatGround (m + r) // P.parts.card = r} :=
  (groundEquiv (m + r)).subtypeEquiv fun P => by rw [groundEquiv_card]

/-- The literal target uses the same blocks and the same minimum parity on
both label types. -/
private def literalTargetEquiv (r m : ℕ) :
    {P : Cuts.Partition r m // Cuts.MinimumParity P} ≃
      Fibers.LiteralTarget m r where
  toFun P := ⟨(partitionEquiv r m P.val).val, (partitionEquiv r m P.val).property,
    (minimumParity_iff P.val).mp P.property⟩
  invFun Q := by
    let P := (partitionEquiv r m).symm ⟨Q.val, Q.property.1⟩
    refine ⟨P, (minimumParity_iff P).mpr ?_⟩
    change Fibers.MinimumParity (partitionEquiv r m P).val
    rw [Equiv.apply_symm_apply]
    exact Q.property.2
  left_inv P := Subtype.ext (Equiv.symm_apply_apply (partitionEquiv r m) P.val)
  right_inv Q := by
    apply Subtype.ext
    exact congrArg (fun P : {P : NatGround (m + r) // P.parts.card = r} => P.val)
      (Equiv.apply_symm_apply (partitionEquiv r m) ⟨Q.val, Q.property.1⟩)

private theorem evenTail_iff {r m : ℕ} (Q : Fibers.LiteralTarget m r) :
    Fibers.EvenTail Q.val ↔ m % 2 = 0 := by
  by_cases hr : 0 < r
  · exact Fibers.tail_iff_even_excess Q hr
  · have hr' : r = 0 := by omega
    subst r
    have hm : m = 0 := by
      by_contra h
      exact (Fibers.target_zero_blocks_empty m (Nat.pos_of_ne_zero h)).false Q
    subst m
    exact ⟨fun _ => rfl, fun _ A hA => by have := Q.property.1; simp_all⟩

/-- The even tail on actual partitions is equivalent to even excess in
the minimum-parity carrier, including the empty partition. -/
def targetEquiv (r m : ℕ) :
    Fibers.Target m r ≃ Cuts.EvenMinimumPartition r m where
  toFun Q :=
    let P := (literalTargetEquiv r m).symm Q.val
    ⟨P.val, P.property, (evenTail_iff Q.val).mp Q.property⟩
  invFun P :=
    let Q := literalTargetEquiv r m ⟨P.val, P.property.1⟩
    ⟨Q, (evenTail_iff Q).mpr P.property.2⟩
  left_inv Q := Subtype.ext ((literalTargetEquiv r m).apply_symm_apply Q.val)
  right_inv P := by
    apply Subtype.ext
    exact congrArg (fun Q : {Q : Cuts.Partition r m // Cuts.MinimumParity Q} => Q.val)
      ((literalTargetEquiv r m).symm_apply_apply ⟨P.val, P.property.1⟩)

/-- The exact carrier equivalence required by Corollary 4.7. -/
def oddBlocksEquiv (r m : ℕ) :
    Cuts.OddPartitions r m ≃ Cuts.DecoratedFixed r m :=
  (sourceEquiv r m).trans ((Fibers.q94Equiv m r).trans
    (((targetEquiv r m).prodCongr (Equiv.refl _)).trans (Equiv.prodComm _ _)))

/-- Use the fixed-point equivalence to obtain an actual pair of Stirling
partitions and its decoration. -/
noncomputable def oddBlocksFixedPairEquiv (r m : ℕ) :
    Cuts.OddPartitions r m ≃
      (Fin m → Bool) × {p : Cuts.PartitionPairs r m // Cuts.partitionInvolute p = p} :=
  (oddBlocksEquiv r m).trans ((Equiv.refl _).prodCongr (Cuts.partitionFixedEquiv r m).symm)

/-- Corollary 4.7 with the carrier equivalence supplied by the bijection. -/
theorem corollary_4_7 (r m : ℕ) :
    (Fintype.card (Cuts.OddPartitions r m) : ℤ) =
      2 ^ m * (∑ k ∈ range (m + 1),
        (-1 : ℤ) ^ k * Nat.stirlingSecond (k + r) r * Nat.stirlingSecond (m - k + r) r) :=
  Cuts.corollary_4_7_of_equiv r m (oddBlocksEquiv r m)

private def lastSegmentWord (r m : ℕ) : Cuts.Word (r + 1) m :=
  ⟨fun i => if i = Fin.last r then List.replicate m 0 else [], by
    unfold Cuts.weight
    rw [sum_eq_single (Fin.last r)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp⟩

private theorem lastSegmentWord_record (r m : ℕ) (i : Fin (r + 1)) :
    (Cuts.record (lastSegmentWord r m) i).val = i.val := by
  rw [Cuts.record, Cuts.position, Cuts.positionEquiv]
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, Nat.add_zero]
  calc
    _ = ∑ _j : Fin i.val, (1 : ℕ) := by
      apply sum_congr rfl
      intro j _
      have h : Fin.castLE i.isLt.le j ≠ Fin.last r := by
        intro he
        have hv := congrArg Fin.val he
        have hi := i.isLt
        have hj := j.isLt
        change j.val = r at hv
        omega
      simp [Cuts.segmentSize, lastSegmentWord, h]
    _ = i.val := by simp

/-- A literal target for positive block count. Its records are the first
`r` labels and all nonrecords follow the final record. -/
private noncomputable def literalTargetOfPositive (m r : ℕ) (hr : 0 < r) :
    Fibers.LiteralTarget m r := by
  cases r with
  | zero => omega
  | succ k =>
    let P := Cuts.partitionEquiv (k + 1) m (lastSegmentWord k m)
    refine literalTargetEquiv (k + 1) m ⟨P, ?_⟩
    intro i
    rw [show ⇑(Cuts.minima P) = Cuts.record (lastSegmentWord k m) from
      Cuts.minima_equiv_word _, lastSegmentWord_record]

/-- Precisely when the literal target admits the required uniform fibers.
At zero blocks and positive excess, the requirement is vacuous. -/
theorem literal_q94_iff (m r : ℕ) :
    Fibers.LiteralUniformFibers m r ↔ m % 2 = 0 ∨ r = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra h
    have hm : m % 2 = 1 := by omega
    have hr : 0 < r := by omega
    let P := literalTargetOfPositive m r hr
    have hs := Fibers.odd_excess_empty m r hm
    have he : IsEmpty {Q : Fibers.Source m r // f Q = P} :=
      ⟨fun Q => hs.false Q.val⟩
    have hcard := hf P
    rw [Nat.card_eq_zero.mpr (Or.inl he)] at hcard
    exact (pow_ne_zero m (by decide : (2 : ℕ) ≠ 0)) hcard.symm
  · rintro (hm | rfl)
    · exact Fibers.q94_literal_even m r hm
    · by_cases hm : m = 0
      · subst m
        exact Fibers.q94_literal_even 0 0 rfl
      · have hm' := Nat.pos_of_ne_zero hm
        have hs := Fibers.source_zero_blocks_empty m hm'
        have ht := Fibers.target_zero_blocks_empty m hm'
        exact ⟨fun Q => (hs.false Q).elim, fun P => (ht.false P).elim⟩

theorem smallest_literal_fiber_card
    (f : Fibers.Source 1 1 → Fibers.LiteralTarget 1 1) :
    Nat.card {Q : Fibers.Source 1 1 // f Q = Fibers.smallestLiteralTarget} = 0 := by
  have hs := Fibers.smallest_literal_counterexample.1
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun Q => hs.false Q.val⟩)

/-- The printed Q9.4 claim with minima parity alone. -/
def literalClaim : Prop := ∀ m r : ℕ, Fibers.LiteralUniformFibers m r

/-- The printed statement fails at one excess label and two odd blocks. -/
theorem literal_q94_false : ¬ literalClaim := by
  intro H
  obtain ⟨f, hf⟩ := H 1 1
  have hs := Fibers.odd_excess_empty 1 1 (by decide)
  have he : IsEmpty {Q : Fibers.Source 1 1 // f Q = Fibers.smallestLiteralTarget} :=
    ⟨fun Q => hs.false Q.val⟩
  have h := hf Fibers.smallestLiteralTarget
  rw [Nat.card_eq_zero.mpr (Or.inl he)] at h
  omega


end D5.S3.Combinatorics.Partitions.OddBlocks.Bridge
