/- GID: D5/S3/Combinatorics/Partitions/OddBlocks/LastTwoDeletion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/OddBlocks/LastTwoDeletion
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Two-label deletion transfers the minimum between distinct residual blocks. -/

import D5.S3.Combinatorics.Partitions.OddBlocks.FiberCarriers

/-! # Two-label deletion transfers the minimum between distinct residual blocks

Ehrenborg, Happ, Hedmark and Hettle, *Box polynomials and the excedance
matrix*, Questions 9.4 and 9.5, https://arxiv.org/abs/1708.09804v1.
Labels start at zero in Lean. Adding one recovers the paper's labels.
-/

namespace D5.S3.Combinatorics.Partitions.OddBlocks.Fibers

open Finset
open scoped BigOperators

private abbrev ExtendedDistinct (s : Finset ℕ) (k x y : ℕ) :=
  {M : DistinctMarked (insert x (insert y s)) (k + 2) //
    x ∈ M.val.2.1.val ∧ y ∈ M.val.2.2.val}

private abbrev ResidualSplit (s : Finset ℕ) (k : ℕ) :=
  Σ u : {u : Finset ℕ // u ⊆ s}, OddPartitions (s \ u.val) k × Split u.val 0

private theorem adjoin_union (u A B : Finset ℕ) (x y : ℕ) (h : A ∪ B = u) :
    (insert x A) ∪ (insert y B) = insert x (insert y u) := by
  ext z
  rw [← h]
  simp only [mem_insert, mem_union]
  tauto

private theorem complement_adjoin {s u : Finset ℕ} {x y : ℕ}
    (hx : x ∉ s) (hy : y ∉ s) :
    insert x (insert y s) \ insert x (insert y u) = s \ u := by
  ext z
  simp only [mem_sdiff, mem_insert]
  constructor
  · tauto
  · rintro ⟨hz, hu⟩
    exact ⟨Or.inr (Or.inr hz), by
      rintro (rfl | rfl | h)
      · exact hx hz
      · exact hy hz
      · exact hu h⟩

private def adjoinToSplit {s u : Finset ℕ} {x y : ℕ} (hx : x ∉ s) (hy : y ∉ s)
    (hxy : x ≠ y) (hu : u ⊆ s) (E : Split u 0) : Split (insert x (insert y u)) 1 := by
  have hl : E.left ⊆ s := fun _ hz => hu (E.union_eq ▸ mem_union_left _ hz)
  have hr : E.right ⊆ s := fun _ hz => hu (E.union_eq ▸ mem_union_right _ hz)
  refine ⟨insert x E.left, insert y E.right, ?_, adjoin_union u _ _ _ _ E.union_eq, ?_, ?_⟩
  · rw [disjoint_left]
    intro z hz hw
    rcases mem_insert.mp hz with rfl | hz
    · exact (mem_insert.mp hw).elim hxy (fun hw => hx (hr hw))
    · rcases mem_insert.mp hw with rfl | hw
      · exact hy (hl hz)
      · exact disjoint_left.mp E.disjoint hz hw
  · rw [card_insert_of_notMem (fun h => hx (hl h))]
    have hp := E.left_parity
    omega
  · rw [card_insert_of_notMem (fun h => hy (hr h))]
    have hp := E.right_parity
    omega

private def attachEnds {s : Finset ℕ} {k x y : ℕ} (hx : x ∉ s) (hy : y ∉ s)
    (hxy : x ≠ y) (F : ResidualSplit s k) : ExtendedDistinct s k x y := by
  rcases F with ⟨⟨u, hu⟩, Q, E⟩
  let O := adjoinToSplit hx hy hxy hu E
  let Q' : OddPartitions (insert x (insert y s) \ insert x (insert y u)) k :=
    ⟨Q.val.copy (complement_adjoin (u := u) hx hy).symm, Q.property⟩
  let M := addOddPair Q' (insert_subset_insert _ (insert_subset_insert _ hu)) O
  exact ⟨M, mem_insert_self _ _, mem_insert_self _ _⟩

private def removeEnds {s : Finset ℕ} {k x y : ℕ} (hxS : x ∉ s) (hyS : y ∉ s)
    (M : ExtendedDistinct s k x y) : ResidualSplit s k := by
  rcases M with ⟨⟨⟨P, ⟨A, hA⟩, ⟨B, hB⟩⟩, hne⟩, hx, hy⟩
  have hd : Disjoint A B := P.val.disjoint hA hB hne
  have hxB : x ∉ B := fun h => disjoint_left.mp hd hx h
  have hyA : y ∉ A := fun h => disjoint_left.mp hd h hy
  have hAs : A.erase x ⊆ s := by
    intro z hz
    obtain ⟨hZn, hZA⟩ := mem_erase.mp hz
    rcases mem_insert.mp (P.val.subset hA hZA) with h | h
    · exact (hZn h).elim
    · exact (mem_insert.mp h).elim (fun h => (hyA (h ▸ hZA)).elim) id
  have hBs : B.erase y ⊆ s := by
    intro z hz
    obtain ⟨hZn, hZB⟩ := mem_erase.mp hz
    rcases mem_insert.mp (P.val.subset hB hZB) with h | h
    · exact (hxB (h ▸ hZB)).elim
    · exact (mem_insert.mp h).elim (fun h => (hZn h).elim) id
  let u := A.erase x ∪ B.erase y
  have hU : insert x (insert y u) = A ∪ B :=
    (adjoin_union u _ _ x y rfl).symm.trans (by rw [insert_erase hx, insert_erase hy])
  have he :
      insert x (insert y s) \ (A ∪ B) = s \ u := by
    rw [← hU]
    exact complement_adjoin hxS hyS
  let Q := eraseOddPair P hA hB hne
  refine ⟨⟨u, union_subset hAs hBs⟩, ⟨Q.val.copy he, Q.property⟩, ⟨A.erase x, B.erase y,
    hd.mono (erase_subset ..) (erase_subset ..), rfl, ?_, ?_⟩⟩
  · have h : (A.erase x).card + 1 = A.card := card_erase_add_one hx
    have hp := P.property.2 A hA
    omega
  · have h : (B.erase y).card + 1 = B.card := card_erase_add_one hy
    have hp := P.property.2 B hB
    omega


private theorem residual_ext {s : Finset ℕ} {k : ℕ} {M N : ResidualSplit s k}
    (hu : M.1.val = N.1.val) (hp : M.2.1.val.parts = N.2.1.val.parts)
    (ha : M.2.2.left = N.2.2.left) (hb : M.2.2.right = N.2.2.right) : M = N := by
  rcases M with ⟨u, P, A⟩
  rcases N with ⟨v, Q, B⟩
  have huv : u = v := Subtype.ext hu
  subst v
  exact congrArg (Sigma.mk u)
    (Prod.ext (Subtype.ext (Finpartition.ext hp)) (Split.ext ha hb))

/-- Adjoining and then deleting two fresh labels recovers the ordered even split
and the odd partition of its complement. -/
theorem remove_attachEnds {s : Finset ℕ} {k x y : ℕ} (hx : x ∉ s) (hy : y ∉ s)
    (hxy : x ≠ y) (F : ResidualSplit s k) :
    removeEnds hx hy (attachEnds hx hy hxy F) = F := by
  rcases F with ⟨⟨u, hu⟩, Q, E⟩
  have hE : E.left ∪ E.right = u := E.union_eq
  have hA : E.left ⊆ s := fun _ hz => hu (hE ▸ mem_union_left _ hz)
  have hB : E.right ⊆ s := fun _ hz => hu (hE ▸ mem_union_right _ hz)
  have hsA : x ∉ E.left := fun hz => hx (hA hz)
  have hsB : y ∉ E.right := fun hz => hy (hB hz)
  apply residual_ext
  · change (insert x E.left).erase x ∪ (insert y E.right).erase y = u
    rw [erase_insert hsA, erase_insert hsB, E.union_eq]
  · change ((insert (insert x E.left) (insert (insert y E.right) Q.val.parts)).erase
      (insert x E.left)).erase (insert y E.right) = Q.val.parts
    apply erasing_inserted_pair
    · exact left_ne_right (adjoinToSplit hx hy hxy hu E).disjoint
        (odd_nonempty (adjoinToSplit hx hy hxy hu E).left_parity)
    · intro h
      exact hx (mem_sdiff.mp (Q.val.subset h (mem_insert_self _ _))).1
    · intro h
      exact hy (mem_sdiff.mp (Q.val.subset h (mem_insert_self _ _))).1
  · exact erase_insert hsA
  · exact erase_insert hsB

private theorem attach_removeEnds {s : Finset ℕ} {k x y : ℕ} (hx : x ∉ s) (hy : y ∉ s)
    (hxy : x ≠ y) (M : ExtendedDistinct s k x y) :
    attachEnds hx hy hxy (removeEnds hx hy M) = M := by
  rcases M with ⟨⟨⟨P, ⟨A, hA⟩, ⟨B, hB⟩⟩, hne⟩, hxA, hyB⟩
  apply Subtype.ext
  apply Subtype.ext
  apply marked_ext
  · change insert (insert x (A.erase x))
      (insert (insert y (B.erase y)) ((P.val.parts.erase A).erase B)) = P.val.parts
    rw [insert_erase hxA, insert_erase hyB]
    exact reinserting_erased_pair hA hB hne
  · exact insert_erase hxA
  · exact insert_erase hyB

/-- Delete the two prescribed labels when they occupy distinct blocks. In
the residual split the halves have even size, including two empty halves
when the labels were both singletons. -/
private def distinctEndDeletion {s : Finset ℕ} {k x y : ℕ} (hx : x ∉ s) (hy : y ∉ s)
    (hxy : x ≠ y) : ExtendedDistinct s k x y ≃ ResidualSplit s k where
  toFun := removeEnds hx hy
  invFun := attachEnds hx hy hxy
  left_inv := attach_removeEnds hx hy hxy
  right_inv := remove_attachEnds hx hy hxy

private def residualToCases {s : Finset ℕ} {k : ℕ} (F : ResidualSplit s k) :
    OddPartitions s k ⊕ EvenSplitFrame s k := by
  rcases F with ⟨⟨u, hu⟩, Q, E⟩
  exact if h : u.Nonempty then .inr ⟨⟨u, hu, h⟩, Q, E⟩
    else .inl ⟨Q.val.copy (by change s \ u = s; rw [not_nonempty_iff_eq_empty.mp h, sdiff_empty]), Q.property⟩

private def casesToResidual {s : Finset ℕ} {k : ℕ} :
    (OddPartitions s k ⊕ EvenSplitFrame s k) → ResidualSplit s k
  | .inl Q => ⟨⟨∅, empty_subset _⟩,
      ⟨Q.val.copy sdiff_empty.symm, Q.property⟩, ⟨∅, ∅, by simp, by simp, rfl, rfl⟩⟩
  | .inr ⟨⟨u, hu, _⟩, Q, E⟩ => ⟨⟨u, hu⟩, Q, E⟩

private def residualCasesEquiv (s : Finset ℕ) (k : ℕ) :
    ResidualSplit s k ≃ OddPartitions s k ⊕ EvenSplitFrame s k where
  toFun := residualToCases
  invFun := casesToResidual
  left_inv F := by
    rcases F with ⟨⟨u, hu⟩, Q, E⟩
    by_cases h : u.Nonempty
    · simp [residualToCases, casesToResidual, h]
    · have hu0 : u = ∅ := not_nonempty_iff_eq_empty.mp h
      subst u
      have he : E.left ∪ E.right = ∅ := E.union_eq
      have hA : E.left = ∅ := (union_eq_empty.mp he).1
      have hB : E.right = ∅ := (union_eq_empty.mp he).2
      simp only [residualToCases, Finset.not_nonempty_empty, dite_false, casesToResidual]
      exact residual_ext rfl rfl hA.symm hB.symm
  right_inv := by
    rintro (Q | ⟨⟨u, hu, hn⟩, Q, E⟩)
    · simp only [casesToResidual, residualToCases, Finset.not_nonempty_empty]
      exact congrArg Sum.inl (Subtype.ext (Finpartition.ext rfl))
    · simp [casesToResidual, residualToCases, hn]

/-- The full distinct-block deletion step. Two singleton blocks disappear.
Otherwise the least residual label moves across the ordered split and leaves
two marked odd blocks. -/
private def distinctDeletionEquiv {s : Finset ℕ} {k x y : ℕ} (hx : x ∉ s) (hy : y ∉ s)
    (hxy : x ≠ y) :
    ExtendedDistinct s k x y ≃ OddPartitions s k ⊕ DistinctMarked s (k + 2) :=
  (distinctEndDeletion hx hy hxy).trans ((residualCasesEquiv s k).trans
    ((Equiv.refl _).sumCongr (distinctMarkedEquiv s k).symm))


private abbrev MarkedOne (s : Finset ℕ) (k : ℕ) := Σ P : OddPartitions s k, P.val.parts

private abbrev ExtendedSame (s : Finset ℕ) (k x y : ℕ) :=
  Σ P : OddPartitions (insert x (insert y s)) k,
    {A // A ∈ P.val.parts ∧ x ∈ A ∧ y ∈ A}

private def replaceMarkedBlock {s t : Finset ℕ} {k : ℕ} (M : MarkedOne s k)
    (B : Finset ℕ) (hB : B ⊆ t) (hodd : B.card % 2 = 1) (he : s \ M.2.val = t \ B) :
    MarkedOne t k := by
  rcases M with ⟨P, ⟨A, hA⟩⟩
  let Q := addBlock ((eraseBlock P.val hA).copy he) hB (odd_nonempty hodd)
  have hq : Q.parts = insert B (P.val.parts.erase A) := by
    dsimp only [Q]
    rw [addBlock_parts]
    change insert B (eraseBlock P.val hA).parts = _
    rw [eraseBlock_parts]
  have hn : B ∉ P.val.parts.erase A :=
    not_mem_complement_parts ((eraseBlock P.val hA).copy he) (odd_nonempty hodd)
  have hc : Q.parts.card = k := by
    rw [hq, card_insert_of_notMem hn, card_erase_add_one hA, P.property.1]
  refine ⟨⟨Q, hc, ?_⟩, ⟨B, by simp [hq]⟩⟩
  intro D hD
  rw [hq, mem_insert] at hD
  exact hD.elim (fun h => h.symm ▸ hodd) (fun h => P.property.2 D (mem_of_mem_erase h))

private theorem double_erase_insert {s : Finset ℕ} {x y : ℕ} (hx : x ∉ s)
    (hy : y ∉ s) (hxy : x ≠ y) :
    ((insert x (insert y s)).erase x).erase y = s := by
  rw [erase_insert (by simp [hxy, hx]), erase_insert hy]

private theorem double_insert_erase {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A)
    (hy : y ∈ A) (hxy : x ≠ y) :
    insert x (insert y ((A.erase x).erase y)) = A := by
  rw [insert_erase (mem_erase.mpr ⟨hxy.symm, hy⟩), insert_erase hx]

private def attachSame {s : Finset ℕ} {k x y : ℕ} (hx : x ∉ s) (hy : y ∉ s)
    (hxy : x ≠ y) (M : MarkedOne s k) : ExtendedSame s k x y := by
  have hAs := M.1.val.subset M.2.property
  have hxA : x ∉ M.2.val := fun h => hx (hAs h)
  have hc : (insert x (insert y M.2.val)).card % 2 = 1 := by
    rw [card_insert_of_notMem (by simp [hxy, hxA]),
      card_insert_of_notMem (fun h => hy (hAs h))]
    have h := M.1.property.2 _ M.2.property
    omega
  let N := replaceMarkedBlock M (insert x (insert y M.2.val))
    (insert_subset_insert _ (insert_subset_insert _ hAs)) hc (complement_adjoin hx hy).symm
  exact ⟨N.1, N.2.val, N.2.property, mem_insert_self _ _,
    mem_insert_of_mem (mem_insert_self _ _)⟩

private def removeSame {s : Finset ℕ} {k x y : ℕ} (hx : x ∉ s) (hy : y ∉ s)
    (hxy : x ≠ y) (M : ExtendedSame s k x y) : MarkedOne s k := by
  rcases M with ⟨P, A, hA, hxA, hyA⟩
  let B := (A.erase x).erase y
  have hBs : B ⊆ s := by
    intro z hz
    obtain ⟨hzy, h⟩ := mem_erase.mp hz
    obtain ⟨hzx, hzA⟩ := mem_erase.mp h
    simpa [hzx, hzy] using P.val.subset hA hzA
  have ho : B.card % 2 = 1 := by
    have h₁ : (A.erase x).card + 1 = A.card := card_erase_add_one hxA
    have h₂ : B.card + 1 = (A.erase x).card :=
      card_erase_add_one (mem_erase.mpr ⟨hxy.symm, hyA⟩)
    have hp := P.property.2 A hA
    omega
  refine replaceMarkedBlock ⟨P, ⟨A, hA⟩⟩ B hBs ho ?_
  change insert x (insert y s) \ A = s \ B
  conv_lhs => rw [← double_insert_erase hxA hyA hxy]
  exact complement_adjoin hx hy

private theorem markedOne_ext {s : Finset ℕ} {k : ℕ} {M N : MarkedOne s k}
    (hp : M.1.val.parts = N.1.val.parts) (ha : M.2.val = N.2.val) : M = N := by
  rcases M with ⟨P, A⟩
  rcases N with ⟨Q, B⟩
  have hPQ : P = Q := Subtype.ext (Finpartition.ext hp)
  subst Q
  exact congrArg (Sigma.mk P) (Subtype.ext ha)

private theorem extendedSame_ext {s : Finset ℕ} {k x y : ℕ}
    {M N : ExtendedSame s k x y}
    (hp : M.1.val.parts = N.1.val.parts) (ha : M.2.val = N.2.val) : M = N := by
  rcases M with ⟨P, A⟩
  rcases N with ⟨Q, B⟩
  have hPQ : P = Q := Subtype.ext (Finpartition.ext hp)
  subst Q
  exact congrArg (Sigma.mk P) (Subtype.ext ha)

/-- If the two deleted labels occupy one block, that block remains odd and
receives the repeated mark. -/
private def sameEndDeletion {s : Finset ℕ} {k x y : ℕ} (hx : x ∉ s) (hy : y ∉ s)
    (hxy : x ≠ y) : ExtendedSame s k x y ≃ MarkedOne s k where
  toFun := removeSame hx hy hxy
  invFun := attachSame hx hy hxy
  left_inv := by
    rintro ⟨P, A, hA, hxA, hyA⟩
    have h := double_insert_erase hxA hyA hxy
    apply extendedSame_ext
    · change insert (insert x (insert y ((A.erase x).erase y)))
        ((insert ((A.erase x).erase y) (P.val.parts.erase A)).erase
          ((A.erase x).erase y)) = P.val.parts
      have ho : ((A.erase x).erase y).card % 2 = 1 :=
        (removeSame hx hy hxy ⟨P, A, hA, hxA, hyA⟩).1.property.2 _
          (removeSame hx hy hxy ⟨P, A, hA, hxA, hyA⟩).2.property
      have hn : ((A.erase x).erase y) ∉ P.val.parts.erase A := by
        intro hmem
        have hp := mem_of_mem_erase hmem
        obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr (odd_nonempty ho)
        exact (mem_erase.mp hmem).1
          (P.val.eq_of_mem_parts hp hA hz (mem_of_mem_erase (mem_of_mem_erase hz)))
      rw [h, erase_insert hn, insert_erase hA]
    · exact h
  right_inv := by
    rintro ⟨P, A, hA⟩
    have hAs := P.val.subset hA
    have h := double_erase_insert (fun h => hx (hAs h)) (fun h => hy (hAs h)) hxy
    apply markedOne_ext
    · change insert (((insert x (insert y A)).erase x).erase y)
        ((insert (insert x (insert y A)) (P.val.parts.erase A)).erase
          (insert x (insert y A))) = P.val.parts
      have hn : insert x (insert y A) ∉ P.val.parts.erase A := by
        intro hm
        exact hx (P.val.subset (mem_of_mem_erase hm) (mem_insert_self _ _))
      rw [h, erase_insert hn, insert_erase hA]
    · exact h


private abbrev WithEnds (s : Finset ℕ) (k x y : ℕ) :=
  {M : Marked (insert x (insert y s)) k //
    x ∈ M.2.1.val ∧ y ∈ M.2.2.val}

private def markEnds (s : Finset ℕ) (k x y : ℕ) :
    OddPartitions (insert x (insert y s)) k ≃ WithEnds s k x y where
  toFun P := by
    have hx : x ∈ insert x (insert y s) := mem_insert_self _ _
    have hy : y ∈ insert x (insert y s) := mem_insert_of_mem (mem_insert_self _ _)
    exact ⟨⟨P, ⟨P.val.part x, P.val.part_mem.mpr hx⟩,
      ⟨P.val.part y, P.val.part_mem.mpr hy⟩⟩, P.val.mem_part hx, P.val.mem_part hy⟩
  invFun M := M.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨P, A, B⟩, hx, hy⟩
    apply Subtype.ext
    refine marked_ext ?_ ?_ ?_
    · rfl
    · exact P.val.part_eq_of_mem A.property hx
    · exact P.val.part_eq_of_mem B.property hy

private def splitEnds (s : Finset ℕ) (k x y : ℕ) :
    WithEnds s (k + 2) x y ≃ ExtendedSame s (k + 2) x y ⊕ ExtendedDistinct s k x y where
  toFun M := if h : M.val.2.1.val = M.val.2.2.val then
    .inl ⟨M.val.1, M.val.2.1.val, M.val.2.1.property, M.property.1, h.symm ▸ M.property.2⟩
    else .inr ⟨⟨M.val, h⟩, M.property⟩
  invFun
    | .inl ⟨P, A, hA, hx, hy⟩ => ⟨⟨P, ⟨A, hA⟩, ⟨A, hA⟩⟩, hx, hy⟩
    | .inr M => ⟨M.val.val, M.property⟩
  left_inv := by
    rintro ⟨⟨P, ⟨A, hA⟩, ⟨B, hB⟩⟩, hx, hy⟩
    by_cases h : A = B
    · subst B
      simp
    · simp [h]
  right_inv := by
    rintro (⟨P, A, hA, hx, hy⟩ | ⟨⟨⟨P, A, B⟩, hne⟩, hx, hy⟩)
    · simp
    · simp [hne]

private def splitMarks (s : Finset ℕ) (k : ℕ) :
    Marked s k ≃ MarkedOne s k ⊕ DistinctMarked s k where
  toFun M := if h : M.2.1.val = M.2.2.val then .inl ⟨M.1, M.2.1⟩ else .inr ⟨M, h⟩
  invFun
    | .inl ⟨P, A⟩ => ⟨P, A, A⟩
    | .inr M => M.val
  left_inv := by
    rintro ⟨P, ⟨A, hA⟩, ⟨B, hB⟩⟩
    by_cases h : A = B
    · subst B
      simp
    · simp [h]
  right_inv := by
    rintro (⟨P, A⟩ | ⟨⟨P, A, B⟩, hne⟩)
    · simp
    · simp [hne]

private def moveSumFirst (A B C : Type) : (A ⊕ (B ⊕ C)) ≃ (B ⊕ (A ⊕ C)) :=
  (Equiv.sumAssoc A B C).symm.trans
    (((Equiv.sumComm A B).sumCongr (Equiv.refl C)).trans (Equiv.sumAssoc B A C))

/-- Delete two prescribed labels from an odd partition. The left branch
deletes two singleton blocks. The right branch keeps the block count and
returns an ordered pair that may repeat a block. -/
private def deletionEquiv {s : Finset ℕ} (k x y : ℕ) (hx : x ∉ s) (hy : y ∉ s) (hxy : x ≠ y) :
    OddPartitions (insert x (insert y s)) (k + 2) ≃
      OddPartitions s k ⊕ Marked s (k + 2) :=
  (markEnds s (k + 2) x y).trans ((splitEnds s k x y).trans
    (((sameEndDeletion hx hy hxy).sumCongr (distinctDeletionEquiv hx hy hxy)).trans
      ((moveSumFirst _ _ _).trans ((Equiv.refl _).sumCongr (splitMarks s (k + 2)).symm))))

private def lastTwoDeletion (n k : ℕ) :
    OddPartitions (range (n + 2)) (k + 2) ≃
      OddPartitions (range n) k ⊕ Marked (range n) (k + 2) := by
  have hr : range (n + 2) = insert (n + 1) (insert n (range n)) := by
    ext a
    simp only [mem_insert, mem_range]
    omega
  exact Eq.ndrec
    (motive := fun s => OddPartitions s (k + 2) ≃
      OddPartitions (range n) k ⊕ Marked (range n) (k + 2))
    (deletionEquiv k (n + 1) n (by simp) (by simp) (by omega)) hr.symm


private def sourceCongr {s t : Finset ℕ} {k l : ℕ} (hs : s = t) (hk : k = l) :
    OddPartitions s k ≃ OddPartitions t l := by
  subst t
  subst l
  exact Equiv.refl _

/-- The source recurrence written in the paper's excess and half-block
parameters. If the last two labels are singletons the excess stays fixed.
Otherwise the excess drops by two and the ordered marks give two letters
and two bits. -/
def sourceStep (m r : ℕ) :
    Source (m + 2) (r + 1) ≃
      Source (m + 2) r ⊕ (Source m (r + 1) × ((Fin (r + 1) × Bool) × (Fin (r + 1) × Bool))) := by
  let n := m + 2 * (r + 1)
  have h₀ : range ((m + 2) + 2 * (r + 1)) = range (n + 2) := by
    congr 1
    dsimp only [n]
    omega
  have h₁ : range n = range ((m + 2) + 2 * r) := by
    congr 1
    dsimp only [n]
    omega
  have h₂ : 2 * (r + 1) = 2 * r + 2 := by omega
  have e₀ : Source (m + 2) (r + 1) ≃ OddPartitions (range (n + 2)) (2 * r + 2) :=
    sourceCongr h₀ h₂
  have e₁ : OddPartitions (range n) (2 * r) ≃ Source (m + 2) r :=
    sourceCongr h₁ rfl
  have e₂ : Marked (range n) (2 * r + 2) ≃
      Source m (r + 1) × ((Fin (r + 1) × Bool) × (Fin (r + 1) × Bool)) :=
    Eq.ndrec (motive := fun k => Marked (range n) k ≃
      Source m (r + 1) × ((Fin (r + 1) × Bool) × (Fin (r + 1) × Bool)))
      (markedLettersEquiv (range n) (r + 1)) h₂
  exact e₀.trans ((lastTwoDeletion n (2 * r)).trans (e₁.sumCongr e₂))

end D5.S3.Combinatorics.Partitions.OddBlocks.Fibers
