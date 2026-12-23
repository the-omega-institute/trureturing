/- GID: D5/S3/Combinatorics/Graph/Distances/ExactFour/RelabelMasks
   generality: G
   mirror-B: none(waiver:covered-by-exact-four-result-blueprint)
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/ExactFour/Certificates.orderTen_deletion; instance=D5/S3/Combinatorics/Graph/Distances/ExactFour/Certificates.orderTen_deletion
   digest: Relabeling preserves mask weights, pairwise separation and the availability of a safe deletion. -/

module

public import D5.S3.Combinatorics.Graph.Distances.ExactFour.RelabelChecker

/-! # Transport of distinguishing masks under permutations

Relabeling preserves mask weights, pairwise separation and the availability of a safe deletion.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour.Census

def pullMask {n : Nat} (p : Equiv.Perm (Fin n)) (b : Mask n) : Mask n :=
  encode fun i => b.getLsbD (p i)

@[simp] theorem pullMask_bit {n : Nat} (p : Equiv.Perm (Fin n)) (b : Mask n) (i : Fin n) :
    (pullMask p b).getLsbD i = b.getLsbD (p i) := encode_bit _ _

theorem weight_pullMask {n : Nat} (p : Equiv.Perm (Fin n)) (b : Mask n) :
    weight (pullMask p b) = weight b := by
  rw [weight_eq_card, weight_eq_card]
  apply Finset.card_bij (fun i _ => p i)
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hb := (Finset.mem_filter.mp hi).2
    rwa [pullMask_bit] at hb
  · intro i _ j _ h
    exact p.injective h
  · intro i hi
    refine ⟨p.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, p.apply_symm_apply i⟩
    rw [pullMask_bit, p.apply_symm_apply]
    exact (Finset.mem_filter.mp hi).2

theorem pullMask_eq_of_bits {n : Nat} (a b : Mask n)
    (h : ∀ i : Fin n, a.getLsbD i = b.getLsbD i) : a = b :=
  BitVec.eq_of_getLsbD_eq fun i hi => h ⟨i, hi⟩

theorem pullMask_xor {n : Nat} (p : Equiv.Perm (Fin n)) (a b : Mask n) :
    pullMask p (a ^^^ b) = pullMask p a ^^^ pullMask p b := by
  apply pullMask_eq_of_bits
  intro i
  simp only [pullMask_bit, BitVec.getLsbD_xor]

theorem pullMask_or {n : Nat} (p : Equiv.Perm (Fin n)) (a b : Mask n) :
    pullMask p (a ||| b) = pullMask p a ||| pullMask p b := by
  apply pullMask_eq_of_bits
  intro i
  simp only [pullMask_bit, BitVec.getLsbD_or]

theorem pullMask_singleton {n : Nat} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    pullMask p (singleton (p i)) = singleton i := by
  apply pullMask_eq_of_bits
  intro j
  simp only [pullMask_bit, singleton_bit, p.injective.eq_iff]

def pullRows {n : Nat} (p : Equiv.Perm (Fin n)) (A : Fin n → Mask n) : Fin n → Mask n :=
  fun i => pullMask p (A (p i))

@[simp] theorem pullRows_bit {n : Nat} (p : Equiv.Perm (Fin n)) (A : Fin n → Mask n)
    (i j : Fin n) : (pullRows p A i).getLsbD j = (A (p i)).getLsbD (p j) :=
  pullMask_bit _ _ _

theorem codedRows_eq_pullRows {n old new : Nat} (hold : old < 2 ^ edgeCount n)
    (hnew : new < 2 ^ edgeCount n) {p : Equiv.Perm (Fin n)}
    (hp : ∀ i j : Fin n, edge new i j = edge old (p i) (p j)) :
    codedRows n new = pullRows p (codedRows n old) := by
  funext i
  apply pullMask_eq_of_bits
  intro j
  simpa only [pullRows_bit, codedRows_bit hold, codedRows_bit hnew] using hp i j

theorem basisCompatible_pullRows {n : Nat} (p : Equiv.Perm (Fin n)) (A : Fin n → Mask n)
    (h : basisCompatible A) : basisCompatible (pullRows p A) := by
  intro i j hij
  change 4 ≤ weight (pullMask p (A (p i)) ^^^ pullMask p (A (p j)) |||
    singleton i ||| singleton j)
  rw [← pullMask_singleton p i, ← pullMask_singleton p j, ← pullMask_xor,
    ← pullMask_or, ← pullMask_or, weight_pullMask]
  exact h _ _ (fun he => hij (p.injective he))

theorem maskCompatible_pullMask {n : Nat} (p : Equiv.Perm (Fin n)) (A : Fin n → Mask n)
    (b : Mask n) (h : maskCompatible A b) :
    maskCompatible (pullRows p A) (pullMask p b) := by
  intro i
  change 4 ≤ weight (pullMask p (A (p i)) ^^^ pullMask p b ||| singleton i)
  rw [← pullMask_singleton p i, ← pullMask_xor, ← pullMask_or, weight_pullMask]
  exact h (p i)

theorem separated_pullMask {n : Nat} (p : Equiv.Perm (Fin n)) (a b : Mask n)
    (h : separated a b) : separated (pullMask p a) (pullMask p b) := by
  simpa only [separated, ← pullMask_xor, weight_pullMask] using h

theorem hasSeparated_pullRows {n k : Nat} (p : Equiv.Perm (Fin n)) (A : Fin n → Mask n)
    (h : hasSeparated k (admissibleMasks A) = true) :
    hasSeparated k (admissibleMasks (pullRows p A)) = true := by
  obtain ⟨xs, hlen, hm, hp⟩ := (hasSeparated_iff _ _).mp h
  apply (hasSeparated_iff _ _).mpr
  refine ⟨xs.map (pullMask p), by simpa using hlen, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact (mem_admissibleMasks _ _).mpr
      (maskCompatible_pullMask p A a ((mem_admissibleMasks _ _).mp (hm a ha)))
  · rw [List.pairwise_map]
    exact hp.imp (separated_pullMask p _ _)

/-- Relabel a basis and its complement independently. -/
def blockPerm {n m : Nat} (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (n + m)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr p q)).trans finSumFinEquiv

@[simp] theorem blockPerm_left {n m : Nat} (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m))
    (i : Fin n) : blockPerm p q (Fin.castAdd m i) = Fin.castAdd m (p i) := by
  simp [blockPerm]

@[simp] theorem blockPerm_right {n m : Nat} (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m))
    (i : Fin m) : blockPerm p q (Fin.natAdd n i) = Fin.natAdd n (q i) := by
  simp [blockPerm]


private def withApex (p : Equiv.Perm (Fin 10)) : Equiv.Perm (Fin 11) :=
  blockPerm p (Equiv.refl (Fin 1))

@[simp] private theorem withApex_cast (p : Equiv.Perm (Fin 10)) (i : Fin 10) :
    withApex p i.castSucc = (p i).castSucc := blockPerm_left p _ i

@[simp] private theorem withApex_last (p : Equiv.Perm (Fin 10)) :
    withApex p (Fin.last 10) = Fin.last 10 := blockPerm_right p _ 0

private theorem oldJoinMask_symm (R : Fin 10 → Mask 10) (i j : Fin 10) :
    oldJoinMask R i j = oldJoinMask R j i := by
  unfold oldJoinMask
  rw [BitVec.xor_comm, BitVec.or_assoc, BitVec.or_assoc, BitVec.or_comm (singleton i)]

private theorem pull_oldJoinMask (p : Equiv.Perm (Fin 10)) (R : Fin 10 → Mask 10) (i j : Fin 10) :
    oldJoinMask (pullRows p R) i j = pullMask (withApex p) (oldJoinMask R (p i) (p j)) := by
  apply pullMask_eq_of_bits
  intro k
  induction k using Fin.lastCases with
  | last =>
    rw [pullMask_bit _ _ (Fin.last 10), withApex_last]
    simp only [oldJoinMask, Fin.val_last,
      BitVec.getLsbD_setWidth]
    simp only [BitVec.getLsbD_of_ge _ _ (le_refl 10), Bool.and_false]
  | cast k =>
    rw [pullMask_bit _ _ k.castSucc, withApex_cast]
    simp only [oldJoinMask, Fin.val_castSucc,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_xor, pullRows_bit,
      singleton_bit, p.injective.eq_iff]
    have h (x : Fin 10) : decide (x.val < 11) = true := decide_eq_true (by omega)
    rw [h k, h (p k)]

private theorem pull_newJoinMask (p : Equiv.Perm (Fin 10)) (R : Fin 10 → Mask 10) (i : Fin 10) :
    newJoinMask (pullRows p R) i = pullMask (withApex p) (newJoinMask R (p i)) := by
  apply pullMask_eq_of_bits
  intro k
  induction k using Fin.lastCases with
  | last =>
    rw [pullMask_bit _ _ (Fin.last 10), withApex_last]
    simp only [newJoinMask, Fin.val_last,
      BitVec.getLsbD_append, lt_irrefl, ↓reduceIte, Nat.sub_self]
  | cast k =>
    rw [pullMask_bit _ _ k.castSucc, withApex_cast]
    simp only [newJoinMask, Fin.val_castSucc,
      BitVec.getLsbD_append, k.isLt, (p k).isLt, ↓reduceIte, BitVec.getLsbD_not, pullRows_bit]

private theorem oldJoinMask_mem_of_ne (R : Fin 10 → Mask 10) {i j : Fin 10} (h : i ≠ j) :
    oldJoinMask R i j ∈ joinPairMasks R := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact oldJoinMask_mem _ hlt
  · rw [oldJoinMask_symm]
    exact oldJoinMask_mem _ hgt

private theorem mem_joinPairMasks_cases {R : Fin 10 → Mask 10} {m : Mask 11}
    (h : m ∈ joinPairMasks R) :
    (∃ i j : Fin 10, i < j ∧ m = oldJoinMask R i j) ∨
      ∃ i : Fin 10, m = newJoinMask R i := by
  simp only [joinPairMasks, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  rcases h with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨i, j, hij, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

private theorem joinPairMasks_pullRows (p : Equiv.Perm (Fin 10)) (R : Fin 10 → Mask 10)
    (m : Mask 11) :
    m ∈ joinPairMasks (pullRows p R) ↔
      ∃ b ∈ joinPairMasks R, pullMask (withApex p) b = m := by
  constructor
  · intro hm
    rcases mem_joinPairMasks_cases hm with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨oldJoinMask R (p i) (p j),
        oldJoinMask_mem_of_ne R (fun h => hij.ne (p.injective h)), (pull_oldJoinMask p R i j).symm⟩
    · exact ⟨newJoinMask R (p i), newJoinMask_mem _ _, (pull_newJoinMask p R i).symm⟩
  · rintro ⟨b, hb, rfl⟩
    rcases mem_joinPairMasks_cases hb with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
    · have h := pull_oldJoinMask p R (p.symm i) (p.symm j)
      rw [p.apply_symm_apply, p.apply_symm_apply] at h
      rw [← h]
      exact oldJoinMask_mem_of_ne _ (fun e => hij.ne (p.symm.injective e))
    · have h := pull_newJoinMask p R (p.symm i)
      rw [p.apply_symm_apply] at h
      exact h ▸ newJoinMask_mem (pullRows p R) (p.symm i)

private theorem tightFold_bit_iff {n : Nat} (pairs : List (Mask n)) (acc : Mask n) (i : Fin n) :
    (pairs.foldl (fun a b => if weight b = 4 then a ||| b else a) acc).getLsbD i = true ↔
      acc.getLsbD i = true ∨ ∃ b ∈ pairs, weight b = 4 ∧ b.getLsbD i = true := by
  induction pairs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : weight b = 4
    · simp only [h, ↓reduceIte, BitVec.getLsbD_or, Bool.or_eq_true, List.mem_cons]
      aesop
    · simp only [h, ↓reduceIte, List.mem_cons]
      aesop

private theorem tightUnion_bit_iff {n : Nat} (pairs : List (Mask n)) (i : Fin n) :
    (tightUnion pairs).getLsbD i = true ↔
      ∃ b ∈ pairs, weight b = 4 ∧ b.getLsbD i = true := by
  rw [tightUnion, tightFold_bit_iff]
  simp

private theorem deletionOK_iff (R : Fin 10 → Mask 10) :
    deletionOK R = true ↔
      (∃ b ∈ joinPairMasks R, weight b < 4) ∨
      ∃ i : Fin 11, ∀ b ∈ joinPairMasks R, weight b = 4 → b.getLsbD i = false := by
  classical
  unfold deletionOK
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, ← Bool.not_eq_true]
  have hall : ((joinPairMasks R).all fun b => decide (4 ≤ weight b)) = true ↔
      ∀ b ∈ joinPairMasks R, 4 ≤ weight b := by simp [List.all_eq_true]
  rw [hall]
  push Not
  apply or_congr Iff.rfl
  constructor
  · exact bit_outside_tightUnion
  · rintro ⟨i, hi⟩ he
    have hb : (tightUnion (joinPairMasks R)).getLsbD i = true := by
      rw [he, BitVec.getLsbD_allOnes, decide_eq_true i.isLt]
    obtain ⟨b, hm, hw, hb⟩ := (tightUnion_bit_iff _ _).mp hb
    rw [hi b hm hw] at hb
    contradiction

theorem deletionOK_pullRows (p : Equiv.Perm (Fin 10)) (R : Fin 10 → Mask 10)
    (h : deletionOK R = true) : deletionOK (pullRows p R) = true := by
  apply (deletionOK_iff _).mpr
  rcases (deletionOK_iff _).mp h with ⟨b, hb, hw⟩ | ⟨i, hi⟩
  · left
    exact ⟨pullMask _ b, (joinPairMasks_pullRows p R _).mpr ⟨b, hb, rfl⟩,
      by rwa [weight_pullMask]⟩
  · right
    refine ⟨(withApex p).symm i, ?_⟩
    intro b hb hw
    obtain ⟨old, hm, rfl⟩ := (joinPairMasks_pullRows p R _).mp hb
    rw [weight_pullMask] at hw
    rw [pullMask_bit, Equiv.apply_symm_apply]
    exact hi old hm hw

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour.Census
