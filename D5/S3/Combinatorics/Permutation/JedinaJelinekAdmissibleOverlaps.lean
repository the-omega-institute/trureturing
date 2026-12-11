/- GID: D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite counting recurrence and limiting probability for prescribed admissible overlaps. -/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissible overlaps of permutations

Karolína Jediná and Vít Jelínek, [*Avoiding All Patterns Except One*,
arXiv:2612.14788v1](https://arxiv.org/html/2612.14788v1), define admissible
overlaps in §1 and ask for the limiting probability of a prescribed overlap
set in §5. The recurrence partitions by the first later admissible overlap.
Its normalized terms are controlled by the hypergeometric first moment and
a summable factorial bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps

open scoped BigOperators

section Patterns

private theorem card_perm_map {α : Type*} (π : Equiv.Perm α) {A : Finset α} {k : ℕ}
    (hA : A.card = k) : (A.map π.toEmbedding).card = k :=
  by simpa only [Finset.card_map] using hA

/-- Read the relative order of the values of `π` at positions in `A`. -/
private noncomputable def pattern {α : Type*} [LinearOrder α] (π : Equiv.Perm α)
    (A : Finset α) {k : ℕ} (hA : A.card = k) : Equiv.Perm (Fin k) :=
  (A.orderIsoOfFin hA).toEquiv.trans
    ((Finset.equivMap π.toEmbedding A).trans
      ((A.map π.toEmbedding).orderIsoOfFin (card_perm_map π hA)).toEquiv.symm)

private theorem pattern_rank {α : Type*} [LinearOrder α] (π : Equiv.Perm α)
    (A : Finset α) {k : ℕ} (hA : A.card = k) (i : Fin k) :
    π (A.orderEmbOfFin hA i) =
      (A.map π.toEmbedding).orderEmbOfFin (card_perm_map π hA) (pattern π A hA i) := by
  let values := (A.map π.toEmbedding).orderIsoOfFin (card_perm_map π hA)
  let x := Finset.equivMap π.toEmbedding A (A.orderIsoOfFin hA i)
  change (x : α) = (values.toEquiv (values.toEquiv.symm x) : α)
  exact congrArg Subtype.val (values.toEquiv.apply_symm_apply x).symm

private theorem pattern_eq_iff_rank {α : Type*} [LinearOrder α] (π : Equiv.Perm α)
    (A : Finset α) {k : ℕ} (hA : A.card = k) (ρ : Equiv.Perm (Fin k)) :
    pattern π A hA = ρ ↔ ∀ i : Fin k,
      π (A.orderEmbOfFin hA i) =
        (A.map π.toEmbedding).orderEmbOfFin (card_perm_map π hA) (ρ i) := by
  constructor
  · rintro rfl i
    exact pattern_rank π A hA i
  · intro h
    apply Equiv.ext
    intro i
    exact ((A.map π.toEmbedding).orderEmbOfFin (card_perm_map π hA)).injective
      ((pattern_rank π A hA i).symm.trans (h i))

private theorem disjoint_of_separated {α : Type*} [LinearOrder α] {A B : Finset α}
    (hsep : ∀ a ∈ A, ∀ b ∈ B, a < b) : Disjoint A B :=
  Finset.disjoint_left.mpr (fun x hxA hxB => (lt_irrefl x) (hsep x hxA x hxB))

private theorem card_separated_union {α : Type*} [LinearOrder α] {A B : Finset α}
    {a b : ℕ} (hA : A.card = a) (hB : B.card = b)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, x < y) : (A ∪ B).card = a + b := by
  rw [Finset.card_union_of_disjoint (disjoint_of_separated hsep), hA, hB]

/-- The increasing enumeration of a separated union reads the lower block first. -/
private theorem separated_union_order {α : Type*} [LinearOrder α] {A B : Finset α}
    {a b : ℕ} (hA : A.card = a) (hB : B.card = b)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, x < y) (i : Fin a ⊕ Fin b) :
    (A ∪ B).orderEmbOfFin (card_separated_union hA hB hsep) (finSumFinEquiv i) =
      Sum.elim (A.orderEmbOfFin hA) (B.orderEmbOfFin hB) i := by
  let enumerate : Fin (a + b) → α := fun idx =>
    if h : idx.val < a then A.orderEmbOfFin hA ⟨idx.val, h⟩
    else B.orderEmbOfFin hB ⟨idx.val - a, by omega⟩
  have hMem (idx : Fin (a + b)) : enumerate idx ∈ A ∪ B := by
    dsimp only [enumerate]
    split
    · exact Finset.mem_union_left _ (A.orderEmbOfFin_mem hA _)
    · exact Finset.mem_union_right _ (B.orderEmbOfFin_mem hB _)
  have hMono : StrictMono enumerate := by
    intro x y hxy
    have hxy' : x.val < y.val := hxy
    dsimp only [enumerate]
    split <;> split
    · exact (A.orderEmbOfFin hA).strictMono hxy'
    · exact hsep _ (A.orderEmbOfFin_mem hA _) _ (B.orderEmbOfFin_mem hB _)
    · omega
    · apply (B.orderEmbOfFin hB).strictMono
      change x.val - a < y.val - a
      omega
  rw [← Finset.orderEmbOfFin_unique (card_separated_union hA hB hsep) hMem hMono]
  cases i with
  | inl i =>
    rw [finSumFinEquiv_apply_left]
    simp only [enumerate, Fin.val_castAdd, dite_eq_left i.isLt, Sum.elim_inl]
  | inr i =>
    rw [finSumFinEquiv_apply_right]
    have hi : ¬ (Fin.natAdd a i).val < a := by simp
    simp only [enumerate, dite_eq_right hi, Fin.val_natAdd, Nat.add_sub_cancel_left, Sum.elim_inr]

private def low {k n : ℕ} (h : k ≤ n) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb h)

private theorem card_low {k n : ℕ} (h : k ≤ n) : (low h).card = k := by
  simp [low]

private theorem mem_low {k n : ℕ} {h : k ≤ n} {x : Fin n} :
    x ∈ low h ↔ x.val < k := by
  simp only [low, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt
  · intro hx
    exact ⟨⟨x.val, hx⟩, rfl⟩

private theorem orderEmb_low {k n : ℕ} (h : k ≤ n) (i : Fin k) :
    (low h).orderEmbOfFin (card_low h) i = Fin.castLE h i :=
  congrFun (Finset.orderEmbOfFin_unique (card_low h)
    (fun x => mem_low.mpr x.isLt) (Fin.strictMono_castLE h)).symm i

private theorem orderEmb_congr {α : Type*} [LinearOrder α] {A B : Finset α}
    (h : A = B) {k : ℕ} (hA : A.card = k) (hB : B.card = k) :
    A.orderEmbOfFin hA = B.orderEmbOfFin hB := by
  subst B
  rfl

private theorem orderEmb_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪ β) (hf : StrictMono f) (A : Finset α) {k : ℕ} (hA : A.card = k)
    (hMap : (A.map f).card = k) (i : Fin k) :
    (A.map f).orderEmbOfFin hMap i = f (A.orderEmbOfFin hA i) :=
  congrFun (Finset.orderEmbOfFin_unique hMap
    (fun x => Finset.mem_map_of_mem f (A.orderEmbOfFin_mem hA x))
    (hf.comp (A.orderEmbOfFin hA).strictMono)).symm i

private theorem orderEmb_cast {α : Type*} [LinearOrder α] (A : Finset α) {k l : ℕ}
    (hA : A.card = k) (h : k = l) (i : Fin k) :
    A.orderEmbOfFin (hA.trans h) (Fin.cast h i) = A.orderEmbOfFin hA i := by
  subst l
  rfl

private theorem orderEmb_union_first {α : Type*} [LinearOrder α] {A B : Finset α}
    {m j : ℕ} (hmj : m ≤ j) (hA : A.card = m) (hB : B.card = j - m)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, x < y) (i : Fin m) :
    (A ∪ B).orderEmbOfFin ((card_separated_union hA hB hsep).trans (by omega))
      (Fin.castLE hmj i) = A.orderEmbOfFin hA i := by
  have hcast : m + (j - m) = j := by omega
  have hi : Fin.cast hcast (Fin.castAdd (j - m) i) = Fin.castLE hmj i := rfl
  rw [← hi, orderEmb_cast, ← finSumFinEquiv_apply_left]
  exact separated_union_order hA hB hsep (Sum.inl i)

private theorem map_symm_map {α : Type*} (π : Equiv.Perm α) (A : Finset α) :
    (A.map π.symm.toEmbedding).map π.toEmbedding = A := by
  ext x
  simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

private def smallPositions {n j : ℕ} (π : Equiv.Perm (Fin n)) (h : j ≤ n) : Finset (Fin n) :=
  (low h).map π.symm.toEmbedding

private theorem card_smallPositions {n j : ℕ} (π : Equiv.Perm (Fin n)) (h : j ≤ n) :
    (smallPositions π h).card = j :=
  card_perm_map π.symm (card_low h)

private theorem smallPositions_values {n j : ℕ} (π : Equiv.Perm (Fin n)) (h : j ≤ n) :
    (smallPositions π h).map π.toEmbedding = low h :=
  map_symm_map π (low h)

private noncomputable def prefixPattern {n j : ℕ} (π : Equiv.Perm (Fin n)) (h : j ≤ n) :
    Equiv.Perm (Fin j) :=
  pattern π (low h) (card_low h)

private noncomputable def smallestPattern {n j : ℕ} (π : Equiv.Perm (Fin n)) (h : j ≤ n) :
    Equiv.Perm (Fin j) :=
  pattern π (smallPositions π h) (card_smallPositions π h)

private theorem smallest_rank {n j : ℕ} (π : Equiv.Perm (Fin n)) (h : j ≤ n) (i : Fin j) :
    π ((smallPositions π h).orderEmbOfFin (card_smallPositions π h) i) =
      Fin.castLE h (smallestPattern π h i) := by
  rw [pattern_rank, orderEmb_congr (smallPositions_values π h) _ (card_low h), orderEmb_low]
  rfl

private def lowValueRanks {m j : ℕ} (ρ : Equiv.Perm (Fin j)) (h : m ≤ j) : Finset (Fin j) :=
  (low h).map ρ.toEmbedding

private def lift {j n : ℕ} (h : j ≤ n) (A : Finset (Fin j)) : Finset (Fin n) :=
  A.map (Fin.castLEEmb h)

private theorem card_lift {j n k : ℕ} (h : j ≤ n) {A : Finset (Fin j)} (hA : A.card = k) :
    (lift h A).card = k := by
  simpa only [lift, Finset.card_map] using hA

private theorem orderEmb_lift {j n k : ℕ} (h : j ≤ n) (A : Finset (Fin j))
    (hA : A.card = k) (i : Fin k) :
    (lift h A).orderEmbOfFin (card_lift h hA) i = Fin.castLE h (A.orderEmbOfFin hA i) :=
  orderEmb_map (Fin.castLEEmb h) (Fin.strictMono_castLE h) A hA (card_lift h hA) i

private theorem lift_lt_tail {j n : ℕ} (h : j ≤ n) (A : Finset (Fin j)) {B : Finset (Fin n)}
    (hB : ∀ b ∈ B, j ≤ b.val) : ∀ x ∈ lift h A, ∀ y ∈ B, x < y := by
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact Nat.lt_of_lt_of_le i.isLt (hB y hy)

private theorem card_values_union {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) {B : Finset (Fin n)} (hB : B.card = j - m)
    (hTail : ∀ b ∈ B, j ≤ b.val) : (lift hjn (lowValueRanks ρ hmj) ∪ B).card = j :=
  (card_separated_union (card_lift hjn (card_perm_map ρ (card_low hmj))) hB
    (lift_lt_tail hjn _ hTail)).trans (by omega)

/-- The two prescribed values at each shared position agree exactly when the
two size-`m` patterns of the common permutation `ρ` agree. The upper block
`B` is the set of values above the first `j` labels used by the prefix. -/
private theorem diagonal_shared_agreement_iff {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) (B : Finset (Fin n)) (hB : B.card = j - m)
    (hTail : ∀ b ∈ B, j ≤ b.val) :
    (∀ r : Fin m,
      (lift hjn (lowValueRanks ρ hmj) ∪ B).orderEmbOfFin
        (card_values_union hjn hmj ρ hB hTail)
        (ρ ((smallPositions ρ hmj).orderEmbOfFin (card_smallPositions ρ hmj) r)) =
      Fin.castLE hjn (ρ (Fin.castLE hmj r))) ↔
      smallestPattern ρ hmj = prefixPattern ρ hmj := by
  have left_value (r : Fin m) :
      (lift hjn (lowValueRanks ρ hmj) ∪ B).orderEmbOfFin
        (card_values_union hjn hmj ρ hB hTail)
        (ρ ((smallPositions ρ hmj).orderEmbOfFin (card_smallPositions ρ hmj) r)) =
      (lift hjn (lowValueRanks ρ hmj)).orderEmbOfFin
        (card_lift hjn (card_perm_map ρ (card_low hmj))) (smallestPattern ρ hmj r) := by
    rw [smallest_rank]
    exact orderEmb_union_first hmj (card_lift hjn (card_perm_map ρ (card_low hmj))) hB
      (lift_lt_tail hjn _ hTail) _
  have right_value (r : Fin m) :
      Fin.castLE hjn (ρ (Fin.castLE hmj r)) =
      (lift hjn (lowValueRanks ρ hmj)).orderEmbOfFin
        (card_lift hjn (card_perm_map ρ (card_low hmj))) (prefixPattern ρ hmj r) := by
    rw [orderEmb_lift hjn (lowValueRanks ρ hmj) (card_perm_map ρ (card_low hmj)), ← orderEmb_low hmj r]
    exact congrArg (Fin.castLE hjn) (pattern_rank ρ (low hmj) (card_low hmj) r)
  constructor
  · intro agree
    apply Equiv.ext
    intro r
    apply ((lift hjn (lowValueRanks ρ hmj)).orderEmbOfFin
      (card_lift hjn (card_perm_map ρ (card_low hmj)))).injective
    exact (left_value r).symm.trans ((agree r).trans (right_value r))
  · intro equal r
    exact (left_value r).trans (by rw [equal, ← right_value])

end Patterns

section CompatibleFibers

private theorem tail_index {n j : ℕ} (h : j ≤ n) {A : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ A \ low h) : j ≤ x.val :=
  Nat.le_of_not_gt (fun hlt => (Finset.mem_sdiff.mp hx).2 (mem_low.mpr hlt))

private theorem orderEmb_inter_low {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (A : Finset (Fin n)) (hA : A.card = j) (hm : (A ∩ low hjn).card = m)
    (r : Fin m) :
    A.orderEmbOfFin hA (Fin.castLE hmj r) = (A ∩ low hjn).orderEmbOfFin hm r := by
  have hsep : ∀ x ∈ A ∩ low hjn, ∀ y ∈ A \ low hjn, x < y :=
    fun x hx y hy => Nat.lt_of_lt_of_le (mem_low.mp (Finset.mem_inter.mp hx).2)
      (tail_index hjn hy)
  have htail : (A \ low hjn).card = j - m := by
    rw [Finset.card_sdiff, Finset.inter_comm (low hjn) A, hA, hm]
  have hsplit : (A ∩ low hjn) ∪ (A \ low hjn) = A := by
    rw [Finset.union_comm, Finset.sdiff_union_inter]
  rw [← orderEmb_congr hsplit
    ((card_separated_union hm htail hsep).trans (by omega)) hA]
  exact orderEmb_union_first hmj hm htail hsep r

private theorem mem_lift_low {n j : ℕ} (h : j ≤ n) {A : Finset (Fin j)} {x : Fin n}
    (hx : x ∈ lift h A) : x ∈ low h := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact mem_low.mpr i.isLt

private theorem mem_smallPositions {n j : ℕ} (π : Equiv.Perm (Fin n)) (h : j ≤ n)
    {x : Fin n} : x ∈ smallPositions π h ↔ π x ∈ low h := by
  simp only [smallPositions, Finset.mem_map_equiv, Equiv.symm_symm]

/-- The shared positions and values of an actual diagonal-fiber permutation
are the lifts of the two prescribed rank sets. Its common pattern has an
admissible overlap of the shared size. -/
private theorem diagonal_fiber_shared {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin j))
    (hPrefix : prefixPattern π hjn = ρ) (hSmallest : smallestPattern π hjn = ρ)
    (hm : (smallPositions π hjn ∩ low hjn).card = m) :
    (smallPositions π hjn ∩ low hjn = lift hjn (smallPositions ρ hmj)) ∧
    ((low hjn).map π.toEmbedding ∩ low hjn = lift hjn (lowValueRanks ρ hmj)) ∧
    smallestPattern ρ hmj = prefixPattern ρ hmj := by
  let P := low hjn
  let S := smallPositions π hjn
  let V := P.map π.toEmbedding
  let H := lift hjn (smallPositions ρ hmj)
  let K := lift hjn (lowValueRanks ρ hmj)
  have hV : V.card = j := card_perm_map π (card_low hjn)
  have hmV : (V ∩ P).card = m := by
    have hMap : (S ∩ P).map π.toEmbedding = V ∩ P := by
      rw [Finset.map_inter, smallPositions_values π hjn, Finset.inter_comm]
    rw [← hMap, Finset.card_map]
    exact hm
  have prefix_value (i : Fin j) :
      π (Fin.castLE hjn i) = V.orderEmbOfFin hV (ρ i) := by
    rw [← orderEmb_low hjn i]
    exact (pattern_eq_iff_rank π P (card_low hjn) ρ).mp hPrefix i
  have smallest_value (i : Fin j) :
      π (S.orderEmbOfFin (card_smallPositions π hjn) i) = Fin.castLE hjn (ρ i) := by
    rw [← hSmallest]
    exact smallest_rank π hjn i
  have hH : S ∩ P = H := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hxP := mem_lift_low hjn hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      have hLow : ρ i ∈ low hmj := (mem_smallPositions ρ hmj).mp hi
      let r : Fin m := ⟨(ρ i).val, mem_low.mp hLow⟩
      have hr : Fin.castLE hmj r = ρ i := rfl
      refine Finset.mem_inter.mpr ⟨(mem_smallPositions π hjn).mpr ?_, hxP⟩
      change π (Fin.castLE hjn i) ∈ P
      rw [prefix_value, ← hr, orderEmb_inter_low hjn hmj V hV hmV]
      exact (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem _ hmV r)).2
    · rw [hm, card_lift hjn (card_smallPositions ρ hmj)]
  have hK : V ∩ P = K := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      have hvP := mem_lift_low hjn hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
      let r : Fin m := ⟨i.val, mem_low.mp hi⟩
      have hr : Fin.castLE hmj r = i := rfl
      change Fin.castLE hjn (ρ i) ∈ V ∩ P
      refine Finset.mem_inter.mpr ⟨?_, hvP⟩
      rw [← hr, ← smallest_value, orderEmb_inter_low hjn hmj S (card_smallPositions π hjn) hm]
      exact Finset.mem_map_of_mem π.toEmbedding
        (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem _ hm r)).2
    · have hCardK : K.card = m := card_lift hjn (card_perm_map ρ (card_low hmj))
      rw [hmV, hCardK]
  refine ⟨hH, hK, ?_⟩
  let B := V \ P
  have hB : B.card = j - m := by
    dsimp only [B]
    rw [Finset.card_sdiff, Finset.inter_comm P V, hV, hmV]
  have hTail : ∀ b ∈ B, j ≤ b.val := fun _ hb => tail_index hjn hb
  have hUnion : K ∪ B = V := by
    rw [← hK]
    change (V ∩ P) ∪ (V \ P) = V
    rw [Finset.union_comm, Finset.sdiff_union_inter]
  apply (diagonal_shared_agreement_iff hjn hmj ρ B hB hTail).mp
  intro r
  have hpos :
      S.orderEmbOfFin (card_smallPositions π hjn) (Fin.castLE hmj r) =
        Fin.castLE hjn ((smallPositions ρ hmj).orderEmbOfFin (card_smallPositions ρ hmj) r) := by
    rw [orderEmb_inter_low hjn hmj S (card_smallPositions π hjn) hm,
      orderEmb_congr hH hm (card_lift hjn (card_smallPositions ρ hmj))]
    exact orderEmb_lift hjn (smallPositions ρ hmj) (card_smallPositions ρ hmj) r
  rw [orderEmb_congr hUnion _ hV, ← prefix_value, ← hpos, smallest_value]

private abbrev TailChoice {n j : ℕ} (hjn : j ≤ n) (m : ℕ) :=
  ↥((low hjn)ᶜ.powersetCard (j - m))

private def unusedTail {n j : ℕ} (hjn : j ≤ n) (A : Finset (Fin n)) :
    Finset (Fin n) :=
  (low hjn)ᶜ \ A

private theorem card_unusedTail {n j m : ℕ} (hjn : j ≤ n)
    (A : TailChoice hjn m) : (unusedTail hjn A.val).card = n - j - (j - m) := by
  obtain ⟨hSub, hCard⟩ := Finset.mem_powersetCard.mp A.property
  rw [unusedTail, Finset.card_sdiff_of_subset hSub, Finset.card_compl,
    Fintype.card_fin, card_low, hCard]

private theorem tailChoice_sdiff {n j m : ℕ} (hjn : j ≤ n)
    {A : Finset (Fin n)} (hA : A.card = j) (hm : (A ∩ low hjn).card = m) :
    A \ low hjn ∈ (low hjn)ᶜ.powersetCard (j - m) := by
  apply Finset.mem_powersetCard.mpr
  refine ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩
  rw [Finset.card_sdiff, Finset.inter_comm, hA, hm]

private theorem mem_unusedTail_sdiff {n j : ℕ} (hjn : j ≤ n)
    {A : Finset (Fin n)} {x : Fin n} :
    x ∈ unusedTail hjn (A \ low hjn) ↔ x ∉ low hjn ∧ x ∉ A := by
  simp only [unusedTail, Finset.mem_sdiff, Finset.mem_compl]
  tauto

private abbrev DiagonalFiber {n j : ℕ} (hjn : j ≤ n)
    (ρ : Equiv.Perm (Fin j)) (m : ℕ) :=
  {π : Equiv.Perm (Fin n) // prefixPattern π hjn = ρ ∧ smallestPattern π hjn = ρ ∧
    (smallPositions π hjn ∩ low hjn).card = m}

private def diagonalTailValues {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) (π : DiagonalFiber hjn ρ m) : TailChoice hjn m :=
  ⟨(low hjn).map π.val.toEmbedding \ low hjn,
    tailChoice_sdiff hjn (card_perm_map π.val (card_low hjn)) (by
      rw [(diagonal_fiber_shared hjn hmj π.val ρ π.property.1 π.property.2.1
        π.property.2.2).2.1]
      exact card_lift hjn (card_perm_map ρ (card_low hmj)))⟩

private def diagonalTailPositions {n j m : ℕ} (hjn : j ≤ n)
    (ρ : Equiv.Perm (Fin j)) (π : DiagonalFiber hjn ρ m) : TailChoice hjn m :=
  ⟨smallPositions π.val hjn \ low hjn,
    tailChoice_sdiff hjn (card_smallPositions π.val hjn) π.property.2.2⟩

private theorem mem_unusedTail_diagonal_iff {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) (π : DiagonalFiber hjn ρ m) (x : Fin n) :
    x ∈ unusedTail hjn (diagonalTailPositions hjn ρ π).val ↔
      π.val x ∈ unusedTail hjn (diagonalTailValues hjn hmj ρ π).val := by
  change x ∈ unusedTail hjn (smallPositions π.val hjn \ low hjn) ↔
    π.val x ∈ unusedTail hjn ((low hjn).map π.val.toEmbedding \ low hjn)
  simp only [mem_unusedTail_sdiff, mem_smallPositions, Finset.mem_map_equiv,
    Equiv.symm_apply_apply, and_comm]

private noncomputable def diagonalTailPerm {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) (π : DiagonalFiber hjn ρ m) :
    Equiv.Perm (Fin (n - j - (j - m))) :=
  ((unusedTail hjn (diagonalTailPositions hjn ρ π).val).orderIsoOfFin
      (card_unusedTail hjn (diagonalTailPositions hjn ρ π))).toEquiv.trans
    ((Equiv.subtypeEquiv π.val (mem_unusedTail_diagonal_iff hjn hmj ρ π)).trans
      ((unusedTail hjn (diagonalTailValues hjn hmj ρ π).val).orderIsoOfFin
        (card_unusedTail hjn (diagonalTailValues hjn hmj ρ π))).toEquiv.symm)

/-- Extract the two chosen tail subsets and the relative permutation on the unused tail. -/
private noncomputable def diagonalFiberEncode {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) (π : DiagonalFiber hjn ρ m) :
    TailChoice hjn m × TailChoice hjn m × Equiv.Perm (Fin (n - j - (j - m))) :=
  (diagonalTailValues hjn hmj ρ π, diagonalTailPositions hjn ρ π,
    diagonalTailPerm hjn hmj ρ π)

/-- The extracted unused-tail permutation gives the ranks of the original values. -/
private theorem diagonalFiberEncode_tail_rank {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) (π : DiagonalFiber hjn ρ m)
    (i : Fin (n - j - (j - m))) :
    π.val ((unusedTail hjn (diagonalTailPositions hjn ρ π).val).orderEmbOfFin
      (card_unusedTail hjn (diagonalTailPositions hjn ρ π)) i) =
    (unusedTail hjn (diagonalTailValues hjn hmj ρ π).val).orderEmbOfFin
      (card_unusedTail hjn (diagonalTailValues hjn hmj ρ π))
      ((diagonalFiberEncode hjn hmj ρ π).2.2 i) := by
  let values := (unusedTail hjn (diagonalTailValues hjn hmj ρ π).val).orderIsoOfFin
    (card_unusedTail hjn (diagonalTailValues hjn hmj ρ π))
  let x := Equiv.subtypeEquiv π.val (mem_unusedTail_diagonal_iff hjn hmj ρ π)
    ((unusedTail hjn (diagonalTailPositions hjn ρ π).val).orderIsoOfFin
      (card_unusedTail hjn (diagonalTailPositions hjn ρ π)) i)
  change (x : Fin n) = (values.toEquiv (values.toEquiv.symm x) : Fin n)
  exact congrArg Subtype.val (values.toEquiv.apply_symm_apply x).symm

private def upperRank {m j : ℕ} (hmj : m ≤ j) (i : Fin (j - m)) : Fin j :=
  ⟨m + i.val, by have := i.isLt; omega⟩

private theorem orderEmb_union_last {α : Type*} [LinearOrder α] {A B : Finset α}
    {m j : ℕ} (hmj : m ≤ j) (hA : A.card = m) (hB : B.card = j - m)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, x < y) (i : Fin (j - m)) :
    (A ∪ B).orderEmbOfFin ((card_separated_union hA hB hsep).trans (by omega))
      (upperRank hmj i) = B.orderEmbOfFin hB i := by
  have hcast : m + (j - m) = j := by omega
  have hi : Fin.cast hcast (Fin.natAdd m i) = upperRank hmj i := rfl
  rw [← hi, orderEmb_cast, ← finSumFinEquiv_apply_right]
  exact separated_union_order hA hB hsep (Sum.inr i)

private theorem mem_lift_iff {n j : ℕ} (hjn : j ≤ n) (A : Finset (Fin j)) (i : Fin j) :
    Fin.castLE hjn i ∈ lift hjn A ↔ i ∈ A := by
  simp only [lift, Finset.mem_map]
  constructor
  · rintro ⟨k, hk, heq⟩
    exact (Fin.castLEEmb hjn).injective heq ▸ hk
  · intro hi
    exact ⟨i, hi, rfl⟩

private theorem mem_lift_lowValueRanks {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) (i : Fin j) :
    Fin.castLE hjn (ρ i) ∈ lift hjn (lowValueRanks ρ hmj) ↔ i.val < m := by
  rw [mem_lift_iff, lowValueRanks, Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_low]

private noncomputable def upperValueEquiv {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) :
    Fin (j - m) ≃ ↥(low hjn \ lift hjn (lowValueRanks ρ hmj)) := by
  let value (b : Fin (j - m)) : ↥(low hjn \ lift hjn (lowValueRanks ρ hmj)) :=
    ⟨Fin.castLE hjn (ρ (upperRank hmj b)), Finset.mem_sdiff.mpr
      ⟨mem_low.mpr (ρ (upperRank hmj b)).isLt, fun h =>
        (Nat.not_lt.mpr (Nat.le_add_right _ _))
          ((mem_lift_lowValueRanks hjn hmj ρ (upperRank hmj b)).mp h)⟩⟩
  refine Equiv.ofBijective value ⟨?_, ?_⟩
  · intro b c h
    have heq := congrArg Subtype.val h
    have hrank := ρ.injective ((Fin.castLEEmb hjn).injective heq)
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hrank))
  · intro y
    obtain ⟨hy, hyK⟩ := Finset.mem_sdiff.mp y.property
    let k : Fin j := ⟨y.val.val, mem_low.mp hy⟩
    have hk : Fin.castLE hjn k = y.val := rfl
    let i := ρ.symm k
    have hi : ρ i = k := ρ.apply_symm_apply k
    have hLower : m ≤ i.val := by
      apply Nat.le_of_not_gt
      intro h
      apply hyK
      rw [← hk, ← hi]
      exact (mem_lift_lowValueRanks hjn hmj ρ i).mpr h
    let b : Fin (j - m) := ⟨i.val - m, by have := i.isLt; omega⟩
    have hb : upperRank hmj b = i := Fin.ext (Nat.add_sub_of_le hLower)
    refine ⟨b, Subtype.ext ?_⟩
    change Fin.castLE hjn (ρ (upperRank hmj b)) = y.val
    rw [hb, hi, hk]

private theorem upperValueEquiv_apply {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) (b : Fin (j - m)) :
    (upperValueEquiv hjn hmj ρ b).val = Fin.castLE hjn (ρ (upperRank hmj b)) := rfl

private def threeBlocks {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hBA : ∀ x ∈ B, x ∉ A) (hCA : ∀ x ∈ C, x ∉ A) (hCB : ∀ x ∈ C, x ∉ B)
    (hCover : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C) :
    (↥A ⊕ ↥B ⊕ ↥C) ≃ α where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  invFun x := if hA : x ∈ A then .inl ⟨x, hA⟩
    else if hB : x ∈ B then .inr (.inl ⟨x, hB⟩)
    else .inr (.inr ⟨x, ((hCover x).resolve_left hA).resolve_left hB⟩)
  left_inv x := by
    rcases x with a | b | c
    · exact dite_eq_left a.property
    · dsimp only [Sum.elim_inr, Sum.elim_inl]
      rw [dite_eq_right (hBA _ b.property), dite_eq_left b.property]
    · dsimp only [Sum.elim_inr, Sum.elim_inl]
      rw [dite_eq_right (hCA _ c.property), dite_eq_right (hCB _ c.property)]
  right_inv x := by
    dsimp only
    split
    · rfl
    · split <;> rfl

private def tailDomainBlocks {n j m : ℕ} (hjn : j ≤ n) (C : TailChoice hjn m) :
    (↥(low hjn) ⊕ ↥C.val ⊕ ↥(unusedTail hjn C.val)) ≃ Fin n :=
  threeBlocks
    (fun _ hx => Finset.mem_compl.mp ((Finset.mem_powersetCard.mp C.property).1 hx))
    (fun _ hx => Finset.mem_compl.mp (Finset.mem_sdiff.mp hx).1)
    (fun _ hx => (Finset.mem_sdiff.mp hx).2) (by
      intro x
      by_cases hP : x ∈ low hjn
      · exact Or.inl hP
      by_cases hC : x ∈ C.val
      · exact Or.inr (Or.inl hC)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hP, hC⟩)))

private theorem mem_tailChoice_not_low {n j m : ℕ} (hjn : j ≤ n) (B : TailChoice hjn m)
    {x : Fin n} (hx : x ∈ B.val) : x ∉ low hjn :=
  Finset.mem_compl.mp ((Finset.mem_powersetCard.mp B.property).1 hx)

private theorem tailChoice_index {n j m : ℕ} (hjn : j ≤ n) (B : TailChoice hjn m) :
    ∀ x ∈ B.val, j ≤ x.val :=
  fun _ hx => Nat.le_of_not_gt (fun h => mem_tailChoice_not_low hjn B hx (mem_low.mpr h))

private def tailValueBlocks {n j m : ℕ} (hjn : j ≤ n) (K : Finset (Fin n))
    (hK : K ⊆ low hjn) (B : TailChoice hjn m) :
    (↥(K ∪ B.val) ⊕ ↥(low hjn \ K) ⊕ ↥(unusedTail hjn B.val)) ≃ Fin n :=
  threeBlocks
    (fun _ hx h =>
      (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp hx).2
        (fun hB => mem_tailChoice_not_low hjn B hB (Finset.mem_sdiff.mp hx).1))
    (fun _ hx h =>
      (Finset.mem_union.mp h).elim
        (fun hKx => Finset.mem_compl.mp (Finset.mem_sdiff.mp hx).1 (hK hKx))
        (Finset.mem_sdiff.mp hx).2)
    (fun _ hx h => Finset.mem_compl.mp (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp h).1)
    (by
      intro x
      by_cases hV : x ∈ K ∪ B.val
      · exact Or.inl hV
      have hKx : x ∉ K := fun h => hV (Finset.mem_union_left _ h)
      have hBx : x ∉ B.val := fun h => hV (Finset.mem_union_right _ h)
      by_cases hP : x ∈ low hjn
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hP, hKx⟩))
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hP, hBx⟩)))

private noncomputable def assembleThree {α : Type*} {A B C U V W : Finset α}
    (dom : (↥A ⊕ ↥B ⊕ ↥C) ≃ α) (ran : (↥U ⊕ ↥V ⊕ ↥W) ≃ α)
    (eA : ↥A ≃ ↥U) (eB : ↥B ≃ ↥V) (eC : ↥C ≃ ↥W) : Equiv.Perm α :=
  dom.symm.trans ((Equiv.sumCongr eA (Equiv.sumCongr eB eC)).trans ran)

private theorem assembleThree_apply {α : Type*} {A B C U V W : Finset α}
    (dom : (↥A ⊕ ↥B ⊕ ↥C) ≃ α) (ran : (↥U ⊕ ↥V ⊕ ↥W) ≃ α)
    (eA : ↥A ≃ ↥U) (eB : ↥B ≃ ↥V) (eC : ↥C ≃ ↥W) (x : ↥A ⊕ ↥B ⊕ ↥C) :
    assembleThree dom ran eA eB eC (dom x) = ran (Equiv.sumCongr eA (Equiv.sumCongr eB eC) x) := by
  simp [assembleThree]

private theorem tailChoice_card {n j m : ℕ} {hjn : j ≤ n} (B : TailChoice hjn m) :
    B.val.card = j - m :=
  (Finset.mem_powersetCard.mp B.property).2

private theorem diagonal_assembled_ranks {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) (B C : TailChoice hjn m)
    (γ : Equiv.Perm (Fin (n - j - (j - m)))) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ i : Fin j, π (Fin.castLE hjn i) =
        (lift hjn (lowValueRanks ρ hmj) ∪ B.val).orderEmbOfFin
          (card_values_union hjn hmj ρ (tailChoice_card B) (tailChoice_index hjn B)) (ρ i)) ∧
      (∀ b : Fin (j - m), π (C.val.orderEmbOfFin (tailChoice_card C) b) =
        Fin.castLE hjn (ρ (upperRank hmj b))) ∧
      (∀ u : Fin (n - j - (j - m)),
        π ((unusedTail hjn C.val).orderEmbOfFin (card_unusedTail hjn C) u) =
          (unusedTail hjn B.val).orderEmbOfFin (card_unusedTail hjn B) (γ u)) := by
  let P := low hjn
  let K := lift hjn (lowValueRanks ρ hmj)
  let V := K ∪ B.val
  let hV := card_values_union hjn hmj ρ (tailChoice_card B) (tailChoice_index hjn B)
  let dom := tailDomainBlocks hjn C
  let ran := tailValueBlocks hjn K (fun _ hx => mem_lift_low hjn hx) B
  let eP := (P.orderIsoOfFin (card_low hjn)).toEquiv
  let eV := (V.orderIsoOfFin hV).toEquiv
  let eC := (C.val.orderIsoOfFin (tailChoice_card C)).toEquiv
  let eD := ((unusedTail hjn C.val).orderIsoOfFin (card_unusedTail hjn C)).toEquiv
  let eR := ((unusedTail hjn B.val).orderIsoOfFin (card_unusedTail hjn B)).toEquiv
  let fP := eP.symm.trans (ρ.trans eV)
  let fC := eC.symm.trans (upperValueEquiv hjn hmj ρ)
  let fD := eD.symm.trans (γ.trans eR)
  let π := assembleThree dom ran fP fC fD
  refine ⟨π, ?_, ?_, ?_⟩
  · intro i
    rw [← orderEmb_low hjn i]
    change π (dom (Sum.inl (eP i))) = (eV (ρ i)).val
    rw [assembleThree_apply]
    change (eV (ρ (eP.symm (eP i)))).val = (eV (ρ i)).val
    rw [eP.symm_apply_apply]
  · intro b
    change π (dom (Sum.inr (Sum.inl (eC b)))) = _
    rw [assembleThree_apply]
    change (upperValueEquiv hjn hmj ρ (eC.symm (eC b))).val = _
    rw [eC.symm_apply_apply, upperValueEquiv_apply]
  · intro u
    change π (dom (Sum.inr (Sum.inr (eD u)))) = (eR (γ u)).val
    rw [assembleThree_apply]
    change (eR (γ (eD.symm (eD u)))).val = (eR (γ u)).val
    rw [eD.symm_apply_apply]

private theorem exists_orderEmb_eq {α : Type*} [LinearOrder α] {A : Finset α}
    {k : ℕ} (hA : A.card = k) {x : α} (hx : x ∈ A) :
    ∃ i : Fin k, A.orderEmbOfFin hA i = x := by
  obtain ⟨i, hi⟩ := (A.orderIsoOfFin hA).surjective ⟨x, hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩

private theorem map_eq_of_rank {n k : ℕ} (π : Equiv.Perm (Fin n))
    {A V : Finset (Fin n)} (hA : A.card = k) (hV : V.card = k)
    (ρ : Equiv.Perm (Fin k))
    (hRank : ∀ i : Fin k, π (A.orderEmbOfFin hA i) = V.orderEmbOfFin hV (ρ i)) :
    A.map π.toEmbedding = V := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨i, rfl⟩ := exists_orderEmb_eq hA hx
    rw [Equiv.toEmbedding_apply, hRank]
    exact V.orderEmbOfFin_mem hV _
  · intro hy
    obtain ⟨i, rfl⟩ := exists_orderEmb_eq hV hy
    have h := hRank (ρ.symm i)
    rw [ρ.apply_symm_apply] at h
    exact Finset.mem_map.mpr ⟨_, A.orderEmbOfFin_mem hA _, h⟩

private theorem split_tailChoice {n j m : ℕ} (hjn : j ≤ n) {A : Finset (Fin n)}
    (hA : A ⊆ low hjn) (B : TailChoice hjn m) :
    (A ∪ B.val) ∩ low hjn = A ∧ (A ∪ B.val) \ low hjn = B.val := by
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨hx, hP⟩ := Finset.mem_inter.mp hx
      exact (Finset.mem_union.mp hx).resolve_right
        (fun hB => mem_tailChoice_not_low hjn B hB hP)
    · intro hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, hA hx⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨hx, hP⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp hx).resolve_left (fun h => hP (hA h))
    · intro hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx, mem_tailChoice_not_low hjn B hx⟩

private theorem diagonalFiberEncode_surjective {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) (hCompat : smallestPattern ρ hmj = prefixPattern ρ hmj) :
    Function.Surjective (diagonalFiberEncode hjn hmj ρ) := by
  rintro ⟨B, C, γ⟩
  obtain ⟨π, hPrefix, hUpper, hTail⟩ := diagonal_assembled_ranks hjn hmj ρ B C γ
  let P := low hjn
  let H := lift hjn (smallPositions ρ hmj)
  let K := lift hjn (lowValueRanks ρ hmj)
  let V := K ∪ B.val
  let S := H ∪ C.val
  have hH : H.card = m := card_lift hjn (card_smallPositions ρ hmj)
  have hSep : ∀ x ∈ H, ∀ y ∈ C.val, x < y := lift_lt_tail hjn _ (tailChoice_index hjn C)
  have hS : S.card = j := (card_separated_union hH (tailChoice_card C) hSep).trans (by omega)
  have hV : V.card = j := card_values_union hjn hmj ρ (tailChoice_card B) (tailChoice_index hjn B)
  have hPrefixRank (i : Fin j) : π (P.orderEmbOfFin (card_low hjn) i) =
      V.orderEmbOfFin hV (ρ i) := by
    rw [orderEmb_low]
    exact hPrefix i
  have hSmallestRank (i : Fin j) : π (S.orderEmbOfFin hS i) =
      P.orderEmbOfFin (card_low hjn) (ρ i) := by
    rw [orderEmb_low]
    by_cases hi : i.val < m
    · let r : Fin m := ⟨i.val, hi⟩
      have hIdx : Fin.castLE hmj r = i := rfl
      rw [← hIdx, orderEmb_union_first hmj hH (tailChoice_card C) hSep,
        orderEmb_lift hjn (smallPositions ρ hmj) (card_smallPositions ρ hmj), hPrefix]
      exact (diagonal_shared_agreement_iff hjn hmj ρ B.val
        (tailChoice_card B) (tailChoice_index hjn B)).mpr hCompat r
    · let b : Fin (j - m) := ⟨i.val - m, by have := i.isLt; omega⟩
      have hIdx : upperRank hmj b = i := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt hi))
      rw [← hIdx, orderEmb_union_last hmj hH (tailChoice_card C) hSep]
      exact hUpper b
  have hVmap : P.map π.toEmbedding = V :=
    map_eq_of_rank π (card_low hjn) hV ρ hPrefixRank
  have hSmap : S.map π.toEmbedding = P :=
    map_eq_of_rank π hS (card_low hjn) ρ hSmallestRank
  have hPositions : smallPositions π hjn = S := by
    apply Finset.map_injective π.toEmbedding
    rw [smallPositions_values, hSmap]
  have hPrefPat : prefixPattern π hjn = ρ := by
    apply (pattern_eq_iff_rank π P (card_low hjn) ρ).mpr
    intro i
    rw [orderEmb_congr hVmap _ hV]
    exact hPrefixRank i
  have hSmallPat : smallestPattern π hjn = ρ := by
    apply (pattern_eq_iff_rank π (smallPositions π hjn) (card_smallPositions π hjn) ρ).mpr
    intro i
    rw [orderEmb_congr hPositions _ hS,
      orderEmb_congr (smallPositions_values π hjn) _ (card_low hjn)]
    exact hSmallestRank i
  have hSplitS := split_tailChoice hjn (A := H) (fun _ hx => mem_lift_low hjn hx) C
  have hSplitV := split_tailChoice hjn (A := K) (fun _ hx => mem_lift_low hjn hx) B
  have hOverlap : (smallPositions π hjn ∩ P).card = m := by
    rw [hPositions, hSplitS.1]
    exact hH
  let φ : DiagonalFiber hjn ρ m := ⟨π, hPrefPat, hSmallPat, hOverlap⟩
  have hB : diagonalTailValues hjn hmj ρ φ = B := by
    apply Subtype.ext
    change (P.map π.toEmbedding \ P) = B.val
    rw [hVmap]
    exact hSplitV.2
  have hC : diagonalTailPositions hjn ρ φ = C := by
    apply Subtype.ext
    change smallPositions π hjn \ P = C.val
    rw [hPositions]
    exact hSplitS.2
  refine ⟨φ, Prod.ext hB (Prod.ext hC ?_)⟩
  apply Equiv.ext
  intro u
  apply ((unusedTail hjn (diagonalTailValues hjn hmj ρ φ).val).orderEmbOfFin
    (card_unusedTail hjn (diagonalTailValues hjn hmj ρ φ))).injective
  have hDom := orderEmb_congr (congrArg (fun A : TailChoice hjn m => unusedTail hjn A.val) hC)
    (card_unusedTail hjn (diagonalTailPositions hjn ρ φ)) (card_unusedTail hjn C)
  have hRan := orderEmb_congr (congrArg (fun A : TailChoice hjn m => unusedTail hjn A.val) hB)
    (card_unusedTail hjn (diagonalTailValues hjn hmj ρ φ)) (card_unusedTail hjn B)
  have hRank := (diagonalFiberEncode_tail_rank hjn hmj ρ φ u).symm
  rw [hDom, hRan] at hRank
  change (unusedTail hjn (diagonalTailValues hjn hmj ρ φ).val).orderEmbOfFin
    (card_unusedTail hjn (diagonalTailValues hjn hmj ρ φ))
    ((diagonalFiberEncode hjn hmj ρ φ).2.2 u) =
      (unusedTail hjn (diagonalTailValues hjn hmj ρ φ).val).orderEmbOfFin
        (card_unusedTail hjn (diagonalTailValues hjn hmj ρ φ)) (γ u)
  rw [hRan]
  exact hRank.trans (hTail u)

private theorem eq_of_inter_sdiff_eq {α : Type*} [DecidableEq α] {A B P : Finset α}
    (hInter : A ∩ P = B ∩ P) (hDiff : A \ P = B \ P) : A = B := by
  calc
    A = (A \ P) ∪ (A ∩ P) := (Finset.sdiff_union_inter A P).symm
    _ = (B \ P) ∪ (B ∩ P) := by rw [hInter, hDiff]
    _ = B := Finset.sdiff_union_inter B P

private theorem diagonalFiberEncode_injective {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) : Function.Injective (diagonalFiberEncode hjn hmj ρ) := by
  intro π σ h
  have hB : diagonalTailValues hjn hmj ρ π = diagonalTailValues hjn hmj ρ σ :=
    congrArg Prod.fst h
  have hC : diagonalTailPositions hjn ρ π = diagonalTailPositions hjn ρ σ :=
    congrArg (fun data => data.2.1) h
  have hγ : (diagonalFiberEncode hjn hmj ρ π).2.2 = (diagonalFiberEncode hjn hmj ρ σ).2.2 :=
    congrArg (fun data => data.2.2) h
  have hπ := diagonal_fiber_shared hjn hmj π.val ρ π.property.1 π.property.2.1 π.property.2.2
  have hσ := diagonal_fiber_shared hjn hmj σ.val ρ σ.property.1 σ.property.2.1 σ.property.2.2
  have hV : (low hjn).map π.val.toEmbedding = (low hjn).map σ.val.toEmbedding :=
    eq_of_inter_sdiff_eq (hπ.2.1.trans hσ.2.1.symm) (congrArg Subtype.val hB)
  have hS : smallPositions π.val hjn = smallPositions σ.val hjn :=
    eq_of_inter_sdiff_eq (hπ.1.trans hσ.1.symm) (congrArg Subtype.val hC)
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases hxP : x ∈ low hjn
  · obtain ⟨i, rfl⟩ := exists_orderEmb_eq (card_low hjn) hxP
    have hπRank := (pattern_eq_iff_rank π.val (low hjn) (card_low hjn) ρ).mp π.property.1 i
    have hσRank := (pattern_eq_iff_rank σ.val (low hjn) (card_low hjn) ρ).mp σ.property.1 i
    rw [hπRank, hσRank, orderEmb_congr hV _ (card_perm_map σ.val (card_low hjn))]
  by_cases hxS : x ∈ smallPositions π.val hjn
  · obtain ⟨i, rfl⟩ := exists_orderEmb_eq (card_smallPositions π.val hjn) hxS
    have hπRank := smallest_rank π.val hjn i
    have hσRank := smallest_rank σ.val hjn i
    rw [π.property.2.1] at hπRank
    rw [σ.property.2.1] at hσRank
    rw [hπRank, orderEmb_congr hS _ (card_smallPositions σ.val hjn), hσRank]
  have hx : x ∈ unusedTail hjn (diagonalTailPositions hjn ρ π).val :=
    (mem_unusedTail_sdiff hjn).mpr ⟨hxP, hxS⟩
  obtain ⟨u, rfl⟩ := exists_orderEmb_eq (card_unusedTail hjn (diagonalTailPositions hjn ρ π)) hx
  have hDom := orderEmb_congr (congrArg (fun A : TailChoice hjn m => unusedTail hjn A.val) hC)
    (card_unusedTail hjn (diagonalTailPositions hjn ρ π))
    (card_unusedTail hjn (diagonalTailPositions hjn ρ σ))
  have hRan := orderEmb_congr (congrArg (fun A : TailChoice hjn m => unusedTail hjn A.val) hB)
    (card_unusedTail hjn (diagonalTailValues hjn hmj ρ π))
    (card_unusedTail hjn (diagonalTailValues hjn hmj ρ σ))
  rw [diagonalFiberEncode_tail_rank hjn hmj ρ π u, hDom,
    diagonalFiberEncode_tail_rank hjn hmj ρ σ u, hRan, hγ]

/-- Under shared-pattern compatibility, the diagonal fiber is equivalent to its
tail value set, its tail position set, and a permutation of the unused ranks. -/
private noncomputable def diagonalFiberEquiv {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) (hCompat : smallestPattern ρ hmj = prefixPattern ρ hmj) :
    DiagonalFiber hjn ρ m ≃ TailChoice hjn m × TailChoice hjn m ×
      Equiv.Perm (Fin (n - j - (j - m))) :=
  Equiv.ofBijective (diagonalFiberEncode hjn hmj ρ)
    ⟨diagonalFiberEncode_injective hjn hmj ρ, diagonalFiberEncode_surjective hjn hmj ρ hCompat⟩

/-- The diagonal fiber has the tail-choice count in the compatible case and is empty
in the incompatible case. The binomial factor also covers insufficient tail room. -/
private theorem card_diagonalFiber {n j m : ℕ} (hjn : j ≤ n) (hmj : m ≤ j)
    (ρ : Equiv.Perm (Fin j)) :
    Nat.card (DiagonalFiber hjn ρ m) =
      if smallestPattern ρ hmj = prefixPattern ρ hmj then
        (n - j).choose (j - m) ^ 2 * (n - j - (j - m)).factorial
      else 0 := by
  by_cases hCompat : smallestPattern ρ hmj = prefixPattern ρ hmj
  · rw [ite_eq_left hCompat, Nat.card_congr (diagonalFiberEquiv hjn hmj ρ hCompat)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin, TailChoice, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_compl, card_low, pow_two, Nat.mul_assoc]
  · rw [ite_eq_right hCompat]
    classical
    let : IsEmpty (DiagonalFiber hjn ρ m) := ⟨fun π =>
      hCompat (diagonal_fiber_shared hjn hmj π.val ρ π.property.1 π.property.2.1
        π.property.2.2).2.2⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

end CompatibleFibers

section FiniteRecurrence

private theorem pattern_map_orderEmb {α β : Type*} [LinearOrder α] [LinearOrder β]
    (π : Equiv.Perm α) (ρ : Equiv.Perm β) (positions values : β ↪o α)
    (hRank : ∀ i, π (positions i) = values (ρ i))
    {A : Finset β} {B : Finset α} {k : ℕ} (hA : A.card = k) (hB : B.card = k)
    (hPositions : A.map positions.toEmbedding = B) : pattern π B hB = pattern ρ A hA := by
  subst B
  have hValues : (A.map positions.toEmbedding).map π.toEmbedding =
      (A.map ρ.toEmbedding).map values.toEmbedding := by
    rw [Finset.map_map, Finset.map_map]
    exact congrArg (fun f : β ↪ α => A.map f) (Function.Embedding.ext hRank)
  apply (pattern_eq_iff_rank π _ hB _).mpr
  intro i
  rw [orderEmb_map positions.toEmbedding positions.strictMono A hA hB]
  change π (positions (A.orderEmbOfFin hA i)) = _
  rw [hRank, orderEmb_congr hValues _ (by simpa only [Finset.card_map] using hA),
    orderEmb_map values.toEmbedding values.strictMono _ (card_perm_map ρ hA)]
  exact congrArg values (pattern_rank ρ A hA i)

/-- Restricting twice by the first positions or twice by the smallest values
gives the same pattern as restricting directly to the smaller size. -/
private theorem nested_restriction_patterns {n j k : ℕ} (π : Equiv.Perm (Fin n))
    (hjn : j ≤ n) (hkj : k ≤ j) :
    prefixPattern (prefixPattern π hjn) hkj = prefixPattern π (hkj.trans hjn) ∧
    smallestPattern (smallestPattern π hjn) hkj = smallestPattern π (hkj.trans hjn) := by
  let prefixPositions := (low hjn).orderEmbOfFin (card_low hjn)
  let prefixValues := ((low hjn).map π.toEmbedding).orderEmbOfFin
    (card_perm_map π (card_low hjn))
  let smallestPositions := (smallPositions π hjn).orderEmbOfFin (card_smallPositions π hjn)
  constructor
  · have hPositions : (low hkj).map prefixPositions.toEmbedding = low (hkj.trans hjn) := by
      change (Finset.univ.map (Fin.castLEEmb hkj)).map prefixPositions.toEmbedding =
        Finset.univ.map (Fin.castLEEmb (hkj.trans hjn))
      rw [Finset.map_map]
      exact congrArg (fun f : Fin k ↪ Fin n => Finset.univ.map f)
        (Function.Embedding.ext fun i => orderEmb_low hjn (Fin.castLE hkj i))
    exact (pattern_map_orderEmb π (prefixPattern π hjn) prefixPositions prefixValues
      (pattern_rank π (low hjn) (card_low hjn)) (card_low hkj) (card_low _) hPositions).symm
  · have hPositions : (smallPositions (smallestPattern π hjn) hkj).map
        smallestPositions.toEmbedding = smallPositions π (hkj.trans hjn) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        rw [mem_smallPositions] at hi ⊢
        change π (smallestPositions i) ∈ low (hkj.trans hjn)
        rw [smallest_rank]
        have hi' : ((smallestPattern π hjn) i).val < k := mem_low.mp hi
        exact mem_low.mpr hi'
      · rw [Finset.card_map, card_smallPositions, card_smallPositions]
    exact (pattern_map_orderEmb π (smallestPattern π hjn) smallestPositions prefixPositions
      (fun i => (smallest_rank π hjn i).trans (orderEmb_low hjn _).symm)
      (card_smallPositions (smallestPattern π hjn) hkj) (card_smallPositions π _)
      hPositions).symm

-- The empty shared set makes both local patterns the unique permutation of Fin 0.
example {n j : ℕ} (hjn : j ≤ n) (ρ : Equiv.Perm (Fin j)) (B : Finset (Fin n))
    (hB : B.card = j - 0) (hTail : ∀ b ∈ B, j ≤ b.val) :
    smallestPattern ρ (Nat.zero_le j) = prefixPattern ρ (Nat.zero_le j) := by
  apply (diagonal_shared_agreement_iff hjn (Nat.zero_le j) ρ B hB hTail).mp
  intro r
  exact Fin.elim0 r

-- The full-size prefix and smallest-values patterns both recover the original labels.
private theorem full_patterns {n : ℕ} (π : Equiv.Perm (Fin n)) :
    prefixPattern π (le_refl n) = π ∧ smallestPattern π (le_refl n) = π := by
  have hValues : (low (le_refl n)).map π.toEmbedding = low (le_refl n) := by
    ext x
    simp only [Finset.mem_map_equiv, mem_low, (π.symm x).isLt, x.isLt]
  have hPositions : smallPositions π (le_refl n) = low (le_refl n) := by
    ext x
    simp only [mem_smallPositions, mem_low, (π x).isLt, x.isLt]
  constructor
  · apply (pattern_eq_iff_rank π (low (le_refl n)) (card_low (le_refl n)) π).mpr
    intro i
    rw [orderEmb_congr hValues _ (card_low (le_refl n)), orderEmb_low, orderEmb_low]
    rfl
  · apply Equiv.ext
    intro i
    have hi := smallest_rank π (le_refl n) i
    rw [orderEmb_congr hPositions _ (card_low (le_refl n)), orderEmb_low] at hi
    exact hi.symm

/-- An admissible overlap compares the first positions with the smallest values
read in increasing position order. Both selections are standardized to `Fin k`. -/
noncomputable def admissibleOverlaps {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset ℕ := by
  classical
  exact (Finset.Iic n).filter fun k =>
    ∃ h : k ≤ n, smallestPattern π h = prefixPattern π h

private theorem mem_admissibleOverlaps {n k : ℕ} {π : Equiv.Perm (Fin n)} :
    k ∈ admissibleOverlaps π ↔ ∃ h : k ≤ n, smallestPattern π h = prefixPattern π h := by
  simp only [admissibleOverlaps, Finset.mem_filter, Finset.mem_Iic]
  exact and_iff_right_of_imp fun ⟨h, _⟩ => h

private theorem mem_admissibleOverlaps_iff {n k : ℕ} (π : Equiv.Perm (Fin n)) (h : k ≤ n) :
    k ∈ admissibleOverlaps π ↔ smallestPattern π h = prefixPattern π h := by
  rw [mem_admissibleOverlaps]
  exact ⟨fun ⟨_, equal⟩ => equal, fun equal => ⟨h, equal⟩⟩

private theorem self_mem_admissibleOverlaps {n : ℕ} (π : Equiv.Perm (Fin n)) :
    n ∈ admissibleOverlaps π := by
  rw [mem_admissibleOverlaps_iff π le_rfl, (full_patterns π).1, (full_patterns π).2]

/-- A common size-`j` pattern retains exactly the admissible overlaps through `j`. -/
private theorem admissibleOverlaps_common_pattern {n j : ℕ} (π : Equiv.Perm (Fin n))
    (ρ : Equiv.Perm (Fin j)) (hjn : j ≤ n) (hPrefix : prefixPattern π hjn = ρ)
    (hSmallest : smallestPattern π hjn = ρ) :
    admissibleOverlaps π ∩ Finset.Iic j = admissibleOverlaps ρ := by
  ext k
  simp only [Finset.mem_inter, Finset.mem_Iic]
  by_cases hkj : k ≤ j
  · obtain ⟨hP, hS⟩ := nested_restriction_patterns π hjn hkj
    rw [hPrefix] at hP
    rw [hSmallest] at hS
    rw [mem_admissibleOverlaps_iff π (hkj.trans hjn), mem_admissibleOverlaps_iff ρ hkj,
      ← hP, ← hS, eq_true hkj, and_true]
  · have hk : k ∉ admissibleOverlaps ρ := fun h => hkj (mem_admissibleOverlaps.mp h).choose
    simp only [hkj, and_false, hk]

/-- The number of completions for one compatible pattern and shared size. -/
private def overlapMultiplicity (n j m : ℕ) : ℕ :=
  (n - j).choose (j - m) ^ 2 * (n - j - (j - m)).factorial

/-- The sum of completion multiplicities over the allowed shared sizes in
`X ∪ {j}`. Each size `m` contributes
`(n - j).choose (j - m) ^ 2 * (n - j - (j - m)).factorial`. -/
def overlapWeight (X : Finset ℕ) (n j : ℕ) : ℕ :=
  ∑ m ∈ insert j X, overlapMultiplicity n j m

/-- The number of size-`n` permutations whose admissible overlap set is
exactly `X ∪ {n}`. -/
noncomputable def overlapCount (X : Finset ℕ) (n : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // admissibleOverlaps π = insert n X}

private theorem card_eq_sum_card_fibers {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm

private abbrev CommonPatternFiber {n j : ℕ} (hjn : j ≤ n) (ρ : Equiv.Perm (Fin j)) :=
  {π : Equiv.Perm (Fin n) // prefixPattern π hjn = ρ ∧ smallestPattern π hjn = ρ}

private theorem card_commonPatternFiber {n j : ℕ} (hjn : j ≤ n) (ρ : Equiv.Perm (Fin j)) :
    Nat.card (CommonPatternFiber hjn ρ) =
      ∑ m ∈ admissibleOverlaps ρ, overlapMultiplicity n j m := by
  let shared (π : CommonPatternFiber hjn ρ) : ℕ := (smallPositions π.val hjn ∩ low hjn).card
  let sharedOverlap (π : CommonPatternFiber hjn ρ) : ↥(admissibleOverlaps ρ) :=
    have hm : shared π ≤ j :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_low hjn)
    ⟨shared π, (mem_admissibleOverlaps_iff ρ hm).mpr
      (diagonal_fiber_shared hjn hm π.val ρ π.property.1 π.property.2 rfl).2.2⟩
  rw [card_eq_sum_card_fibers sharedOverlap,
    ← Finset.sum_coe_sort (admissibleOverlaps ρ) (overlapMultiplicity n j)]
  apply Finset.sum_congr rfl
  intro m _
  have hm := (mem_admissibleOverlaps.mp m.property).choose
  let e : {π : CommonPatternFiber hjn ρ // sharedOverlap π = m} ≃ DiagonalFiber hjn ρ m.val :=
    { toFun := fun π => ⟨π.val.val, π.val.property.1, π.val.property.2,
        congrArg Subtype.val π.property⟩
      invFun := fun π => ⟨⟨π.val, π.property.1, π.property.2.1⟩, Subtype.ext π.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, card_diagonalFiber hjn hm,
    ite_eq_left ((mem_admissibleOverlaps_iff ρ hm).mp m.property)]
  rfl

/-- Prescribing the overlaps through `j` counts each possible common pattern
once with the same multiplicity. -/
private theorem card_admissibleOverlaps_through {n j : ℕ} (hjn : j ≤ n)
    (Y : Finset ℕ) (hjY : j ∈ Y) :
    Nat.card {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic j = Y} =
      Nat.card {ρ : Equiv.Perm (Fin j) // admissibleOverlaps ρ = Y} *
        ∑ m ∈ Y, overlapMultiplicity n j m := by
  classical
  let Through := {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic j = Y}
  let Patterns := {ρ : Equiv.Perm (Fin j) // admissibleOverlaps ρ = Y}
  have overlap (π : Through) : j ∈ admissibleOverlaps π.val := by
    have hj : j ∈ admissibleOverlaps π.val ∩ Finset.Iic j := by
      rw [π.property]
      exact hjY
    exact (Finset.mem_inter.mp hj).1
  let common (π : Through) : Patterns :=
    ⟨prefixPattern π.val hjn,
      (admissibleOverlaps_common_pattern π.val _ hjn rfl
        ((mem_admissibleOverlaps_iff π.val hjn).mp (overlap π))).symm.trans π.property⟩
  change Nat.card Through = Nat.card Patterns * _
  rw [card_eq_sum_card_fibers common]
  calc
    _ = ∑ _ : Patterns, ∑ m ∈ Y, overlapMultiplicity n j m := by
      apply Finset.sum_congr rfl
      intro ρ _
      let e : {π : Through // common π = ρ} ≃ CommonPatternFiber hjn ρ.val :=
        { toFun := fun π =>
            have hp : prefixPattern π.val.val hjn = ρ.val := congrArg Subtype.val π.property
            ⟨π.val.val, hp, ((mem_admissibleOverlaps_iff π.val.val hjn).mp (overlap π.val)).trans hp⟩
          invFun := fun π => ⟨⟨π.val,
            (admissibleOverlaps_common_pattern π.val ρ.val hjn π.property.1 π.property.2).trans
              ρ.property⟩, Subtype.ext π.property.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, card_commonPatternFiber, ρ.property]
    _ = _ := by simp [Nat.card_eq_fintype_card]

private theorem laterOverlaps_nonempty {n ℓ : ℕ} (π : Equiv.Perm (Fin n)) (hn : ℓ < n) :
    (admissibleOverlaps π ∩ Finset.Ioc ℓ n).Nonempty :=
  ⟨n, Finset.mem_inter.mpr ⟨self_mem_admissibleOverlaps π, Finset.mem_Ioc.mpr ⟨hn, le_rfl⟩⟩⟩

private noncomputable def firstLaterOverlap {n ℓ : ℕ} (π : Equiv.Perm (Fin n)) (hn : ℓ < n) :
    ↥(Finset.Ioc ℓ n) :=
  let h := laterOverlaps_nonempty π hn
  ⟨_, (Finset.mem_inter.mp (Finset.min'_mem _ h)).2⟩

private theorem firstLaterOverlap_spec {n ℓ : ℕ} (π : Equiv.Perm (Fin n)) (hn : ℓ < n) :
    (firstLaterOverlap π hn).val ∈ admissibleOverlaps π ∧
      ∀ k ∈ admissibleOverlaps π, ℓ < k → (firstLaterOverlap π hn).val ≤ k := by
  refine ⟨(Finset.mem_inter.mp (Finset.min'_mem _ (laterOverlaps_nonempty π hn))).1, ?_⟩
  intro k hk hℓk
  exact Finset.min'_le _ k (Finset.mem_inter.mpr
    ⟨hk, Finset.mem_Ioc.mpr ⟨hℓk, (mem_admissibleOverlaps.mp hk).choose⟩⟩)

private theorem firstLaterOverlap_eq_iff {n ℓ : ℕ} {X : Finset ℕ}
    (hX : ∀ k ∈ X, k ≤ ℓ) (π : Equiv.Perm (Fin n)) (hn : ℓ < n)
    (j : ↥(Finset.Ioc ℓ n)) :
    (admissibleOverlaps π ∩ Finset.Iic ℓ = X ∧ firstLaterOverlap π hn = j) ↔
      admissibleOverlaps π ∩ Finset.Iic j.val = insert j.val X := by
  have hℓj := (Finset.mem_Ioc.mp j.property).1
  obtain ⟨hFirst, hMin⟩ := firstLaterOverlap_spec π hn
  constructor
  · rintro ⟨hBase, rfl⟩
    ext k
    simp only [Finset.mem_inter, Finset.mem_Iic, Finset.mem_insert]
    constructor
    · rintro ⟨hk, hkj⟩
      by_cases hℓk : ℓ < k
      · exact Or.inl (le_antisymm hkj (hMin k hk hℓk))
      · right
        rw [← hBase]
        exact Finset.mem_inter.mpr ⟨hk, Finset.mem_Iic.mpr (le_of_not_gt hℓk)⟩
    · rintro (rfl | hk)
      · exact ⟨hFirst, le_rfl⟩
      · have hkAO : k ∈ admissibleOverlaps π := by
          rw [← hBase] at hk
          exact (Finset.mem_inter.mp hk).1
        exact ⟨hkAO, (hX k hk).trans hℓj.le⟩
  · intro hThrough
    have through (k : ℕ) :
        (k ∈ admissibleOverlaps π ∧ k ≤ j.val) ↔ k = j.val ∨ k ∈ X := by
      simpa only [Finset.mem_inter, Finset.mem_Iic, Finset.mem_insert] using
        (Finset.ext_iff.mp hThrough k)
    refine ⟨?_, ?_⟩
    · ext k
      simp only [Finset.mem_inter, Finset.mem_Iic]
      constructor
      · rintro ⟨hk, hkℓ⟩
        rcases (through k).mp ⟨hk, hkℓ.trans hℓj.le⟩ with rfl | hkX
        · exact (hℓj.not_ge hkℓ).elim
        · exact hkX
      · intro hkX
        exact ⟨((through k).mpr (Or.inr hkX)).1, hX k hkX⟩
    · have hjAO := ((through j.val).mpr (Or.inl rfl)).1
      have hFirst_le := hMin j.val hjAO hℓj
      rcases (through _).mp ⟨hFirst, hFirst_le⟩ with hEq | hFirstX
      · exact Subtype.ext hEq
      · exact ((Finset.mem_Ioc.mp (firstLaterOverlap π hn).property).1.not_ge (hX _ hFirstX)).elim

/-- The permutations with overlap set `X` through `ℓ` partition by their
first overlap in `(ℓ, n]`. The endpoint `n` is always available. -/
private theorem card_firstLaterOverlap_partition {n ℓ : ℕ} {X : Finset ℕ}
    (hX : ∀ k ∈ X, k ≤ ℓ) (hn : ℓ < n) :
    Nat.card {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic ℓ = X} =
      ∑ j ∈ Finset.Ioc ℓ n, overlapCount X j * overlapWeight X n j := by
  let Through := {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic ℓ = X}
  let first (π : Through) := firstLaterOverlap π.val hn
  change Nat.card Through = _
  rw [card_eq_sum_card_fibers first,
    ← Finset.sum_coe_sort (Finset.Ioc ℓ n) (fun j => overlapCount X j * overlapWeight X n j)]
  apply Finset.sum_congr rfl
  intro j _
  let e : {π : Through // first π = j} ≃
      {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic j.val = insert j.val X} :=
    { toFun := fun π => ⟨π.val.val,
        (firstLaterOverlap_eq_iff hX π.val.val hn j).mp ⟨π.val.property, π.property⟩⟩
      invFun := fun π =>
        let h := (firstLaterOverlap_eq_iff hX π.val hn j).mpr π.property
        ⟨⟨π.val, h.1⟩, h.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,
    card_admissibleOverlaps_through (Finset.mem_Ioc.mp j.property).2 _ (Finset.mem_insert_self _ _)]
  rfl

private theorem overlapWeight_self {X : Finset ℕ} {n : ℕ} (hX : ∀ m ∈ X, m ≤ n) :
    overlapWeight X n n = 1 := by
  unfold overlapWeight
  calc
    _ = ∑ m ∈ insert n X, if m = n then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      by_cases heq : m = n
      · subst m
        simp [overlapMultiplicity]
      · have hmX := (Finset.mem_insert.mp hm).resolve_left heq
        have hlt : 0 < n - m := Nat.sub_pos_of_lt (lt_of_le_of_ne (hX m hmX) heq)
        simp [overlapMultiplicity, heq, Nat.choose_eq_zero_of_lt hlt]
    _ = 1 := by simp

/-- The finite counting recurrence at and above the maximum of the prescribed
overlap set. The sum accounts for first overlaps strictly between that maximum
and the full size `n`. -/
private theorem overlapCount_recurrence (X : Finset ℕ) (hX : X.Nonempty) {n : ℕ}
    (hn : X.max' hX ≤ n) :
    let ℓ := X.max' hX
    overlapCount X n + (∑ j ∈ Finset.Ioo ℓ n, overlapCount X j * overlapWeight X n j) =
      overlapCount X ℓ * overlapWeight X n ℓ := by
  dsimp only
  let ℓ := X.max' hX
  have hMax : ∀ k ∈ X, k ≤ ℓ := fun k hk => Finset.le_max' X k hk
  have hℓ : ℓ ∈ X := Finset.max'_mem X hX
  have hBase := card_admissibleOverlaps_through hn X hℓ
  have hInsert : insert ℓ X = X := Finset.insert_eq_of_mem hℓ
  have hBase' :
      Nat.card {π : Equiv.Perm (Fin n) // admissibleOverlaps π ∩ Finset.Iic ℓ = X} =
        overlapCount X ℓ * overlapWeight X n ℓ := by
    unfold overlapCount overlapWeight
    rw [hInsert]
    exact hBase
  change overlapCount X n + (∑ j ∈ Finset.Ioo ℓ n, _) = _
  change ℓ ≤ n at hn
  rcases hn.eq_or_lt with heq | hlt
  · rw [← heq, Finset.Ioo_self, Finset.sum_empty, add_zero, overlapWeight_self hMax, mul_one]
  · rw [← hBase', card_firstLaterOverlap_partition hMax hlt, ← Finset.Ioo_insert_right hlt,
      Finset.sum_insert Finset.right_notMem_Ioo, overlapWeight_self (fun k hk => (hMax k hk).trans hn),
      mul_one]

end FiniteRecurrence

open Filter Finset
open scoped Topology

section OverlapDistribution

/-- Distribution of the intersection size of two size-`j` subsets of a size-`n`
ground set. The first subset is fixed and the second is uniform. -/
private noncomputable def hypergeometricQ (n j m : ℕ) : ℝ :=
  (j.choose m : ℝ) * ((n - j).choose (j - m) : ℝ) / (n.choose j : ℝ)

private theorem hypergeometricQ_nonneg (n j m : ℕ) : 0 ≤ hypergeometricQ n j m := by
  unfold hypergeometricQ
  positivity

private theorem hypergeometricQ_mass {n j : ℕ} (hjn : j ≤ n) :
    (∑ m ∈ range (j + 1), hypergeometricQ n j m) = 1 := by
  have hsplit : j + (n - j) = n := by omega
  have hcount : (∑ m ∈ range (j + 1), j.choose m * (n - j).choose (j - m)) =
      n.choose j := by
    simpa only [hsplit, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
      (Nat.add_choose_eq j (n - j) j).symm
  have hcast : (∑ m ∈ range (j + 1), (j.choose m : ℝ) * ((n - j).choose (j - m) : ℝ)) =
      (n.choose j : ℝ) := by exact_mod_cast hcount
  have hc : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hjn
  unfold hypergeometricQ
  rw [← Finset.sum_div, hcast, div_self hc]

/-- Count an intersection together with a marked member of that intersection. -/
private theorem hypergeometric_weighted_count {n j : ℕ} (hjn : j ≤ n) :
    (∑ m ∈ range (j + 1), m * j.choose m * (n - j).choose (j - m)) =
      j * (n - 1).choose (j - 1) := by
  cases j with
  | zero => simp
  | succ k =>
    have hsplit : k + (n - (k + 1)) = n - 1 := by omega
    change (∑ m ∈ range (k + 1 + 1), m * (k + 1).choose m *
      (n - (k + 1)).choose (k + 1 - m)) = (k + 1) * (n - 1).choose k
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_mul, add_zero]
    calc
      _ = ∑ m ∈ range (k + 1), (k + 1) * (k.choose m *
          (n - (k + 1)).choose (k - m)) := by
        refine sum_congr rfl fun m _ => ?_
        rw [show k + 1 - (m + 1) = k - m by omega,
          Nat.mul_comm (m + 1) ((k + 1).choose (m + 1)),
          ← Nat.add_one_mul_choose_eq, Nat.mul_assoc]
      _ = (k + 1) * (n - 1).choose k := by
        rw [← Finset.mul_sum]
        congr 1
        simpa only [hsplit, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
          (Nat.add_choose_eq k (n - (k + 1)) k).symm

/-- The first moment is exactly `j²/n`, with the zero sample giving moment zero
also when the ground set is empty. -/
private theorem hypergeometricQ_first_moment {n j : ℕ} (hjn : j ≤ n) :
    (∑ m ∈ range (j + 1), (m : ℝ) * hypergeometricQ n j m) =
      (j : ℝ)^2 / (n : ℝ) := by
  by_cases hj : j = 0
  · subst j
    simp [hypergeometricQ]
  have hn : n ≠ 0 := by omega
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hc : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hjn
  have hcount : (∑ m ∈ range (j + 1), (m : ℝ) * (j.choose m : ℝ) *
      ((n - j).choose (j - m) : ℝ)) = (j : ℝ) * ((n - 1).choose (j - 1) : ℝ) := by
    exact_mod_cast hypergeometric_weighted_count hjn
  have hmarked : (n : ℝ) * ((n - 1).choose (j - 1) : ℝ) =
      (n.choose j : ℝ) * (j : ℝ) := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact_mod_cast Nat.add_one_mul_choose_eq n' j'
  unfold hypergeometricQ
  simp_rw [← mul_div_assoc, ← mul_assoc]
  rw [← Finset.sum_div, hcount]
  apply (div_eq_div_iff hc hnreal).mpr
  rw [pow_two]
  calc
    _ = (j : ℝ) * ((n : ℝ) * ((n - 1).choose (j - 1) : ℝ)) := by ac_rfl
    _ = _ := by rw [hmarked]; ac_rfl

/-- The multiplicity for an intersection of size `m`, divided by the number of
size-`n` permutations. If `n - j < j - m`, the complement binomial is zero. -/
private theorem overlapMultiplicity_normalized (n j m : ℕ) (hmj : m ≤ j) (hjn : j ≤ n) :
    (overlapMultiplicity n j m : ℝ) / (n.factorial : ℝ) =
      (m.factorial : ℝ) / (j.factorial : ℝ)^2 * hypergeometricQ n j m := by
  by_cases h : j - m ≤ n - j
  · have hintersection :
        (j.choose m : ℝ) * (m.factorial : ℝ) * ((j - m).factorial : ℝ) =
          (j.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmj
    have hcomplement :
        ((n - j).choose (j - m) : ℝ) * ((j - m).factorial : ℝ) *
          ((n - j - (j - m)).factorial : ℝ) = ((n - j).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    have hground :
        (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
          (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hchoose : (n.choose j : ℝ) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero hjn
    have hchooseComplement : ((n - j).choose (j - m) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero h
    have hquotient :
        (j.factorial : ℝ) / ((j - m).factorial : ℝ) =
          (j.choose m : ℝ) * (m.factorial : ℝ) :=
      (div_eq_iff (by positivity)).mpr hintersection.symm
    simp only [overlapMultiplicity, Nat.cast_mul, Nat.cast_pow, hypergeometricQ]
    calc
      _ = ((n - j).choose (j - m) : ℝ) /
          ((n.choose j : ℝ) * (j.factorial : ℝ) * ((j - m).factorial : ℝ)) := by
        rw [← hground, ← hcomplement]
        field_simp [hchoose, hchooseComplement]
      _ = ((j.factorial : ℝ) / ((j - m).factorial : ℝ)) / (j.factorial : ℝ)^2 *
          (((n - j).choose (j - m) : ℝ) / (n.choose j : ℝ)) := by
        field_simp [hchoose]
      _ = _ := by
        rw [hquotient]
        ring
  · have hzero := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)
    simp [overlapMultiplicity, hypergeometricQ, hzero]

end OverlapDistribution

section LimitEstimates

/-- The contribution from intersection sizes in `X`, with `q n j` the normalized
distribution on the intersection size. -/
private noncomputable def smallIntersectionKernel (X : Finset ℕ) (a : ℕ → ℕ) (q : ℕ → ℕ → ℕ → ℝ)
    (n j : ℕ) : ℝ :=
  (a j : ℝ) / (j.factorial : ℝ)^2 *
    ∑ m ∈ range (j + 1), (if m ∈ X then (m.factorial : ℝ) else 0) * q n j m

/-- The mass and first-moment estimates give convergence at the anchor and in the
sum over `ell < j < n`. -/
private theorem smallIntersectionKernel_limits {X : Finset ℕ} {ell : ℕ} {a : ℕ → ℕ}
    {q : ℕ → ℕ → ℕ → ℝ} (hzero : 0 ∈ X) (hX : ∀ m ∈ X, m ≤ ell)
    (ha : ∀ j, ell ≤ j → a j ≤ j.factorial)
    (hq : ∀ n j m, ell ≤ j → j ≤ n → m ≤ j → 0 ≤ q n j m)
    (hmass : ∀ n j, ell ≤ j → j ≤ n → ∑ m ∈ range (j + 1), q n j m = 1)
    (hmoment : ∀ n j, ell ≤ j → j ≤ n →
      (∑ m ∈ range (j + 1), (m : ℝ) * q n j m) ≤ (j : ℝ)^2 / (n : ℝ)) :
    Tendsto (fun n => smallIntersectionKernel X a q n ell) atTop
      (𝓝 ((a ell : ℝ) / (ell.factorial : ℝ)^2)) ∧
    Tendsto (fun n => ∑ j ∈ Ico (ell + 1) n, smallIntersectionKernel X a q n j) atTop
      (𝓝 (∑' j : ℕ, if ell < j then (a j : ℝ) / (j.factorial : ℝ)^2 else 0)) := by
  let weight (m : ℕ) : ℝ := if m ∈ X then (m.factorial : ℝ) else 0
  let scale (j : ℕ) : ℝ := (a j : ℝ) / (j.factorial : ℝ)^2
  have hscale_nonneg (j : ℕ) : 0 ≤ scale j := by
    dsimp [scale]
    positivity
  have hscale_le {j : ℕ} (hj : ell ≤ j) : scale j ≤ 1 / (j.factorial : ℝ) := by
    dsimp [scale]
    have hfac : 0 < (j.factorial : ℝ) := by positivity
    have ha_real : (a j : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast ha j hj
    calc
      (a j : ℝ) / (j.factorial : ℝ)^2 ≤ (j.factorial : ℝ) / (j.factorial : ℝ)^2 :=
        div_le_div_of_nonneg_right ha_real (by positivity)
      _ = 1 / (j.factorial : ℝ) := by field_simp
  have hweight_nonneg (m : ℕ) : 0 ≤ weight m := by
    dsimp [weight]
    split <;> positivity
  have hweight_le (m : ℕ) : weight m ≤ (ell.factorial : ℝ) := by
    by_cases hm : m ∈ X
    · simp only [weight, ite_eq_left hm]
      exact_mod_cast Nat.factorial_le (hX m hm)
    · simp only [weight, ite_eq_right hm]
      positivity
  have hweight_sub (m : ℕ) : |weight m - 1| ≤ (ell.factorial : ℝ) * (m : ℝ) := by
    by_cases hm : m = 0
    · subst m
      simp [weight, hzero]
    · have hm_real : (1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      have hfac_one : (1 : ℝ) ≤ (ell.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos ell
      have habs : |weight m - 1| ≤ (ell.factorial : ℝ) := by
        exact abs_le.mpr ⟨by linarith [hweight_nonneg m], by linarith [hweight_le m]⟩
      exact habs.trans (le_mul_of_one_le_right (by positivity) hm_real)
  have hnonneg {n j : ℕ} (hj : ell ≤ j) (hjn : j ≤ n) :
      0 ≤ smallIntersectionKernel X a q n j := by
    change 0 ≤ scale j * ∑ m ∈ range (j + 1), weight m * q n j m
    refine mul_nonneg (hscale_nonneg j) (sum_nonneg fun m hm => ?_)
    exact mul_nonneg (hweight_nonneg m) (hq n j m hj hjn (Nat.lt_succ_iff.mp (mem_range.mp hm)))
  have hbound {n j : ℕ} (hj : ell ≤ j) (hjn : j ≤ n) :
      smallIntersectionKernel X a q n j ≤ (ell.factorial : ℝ) / (j.factorial : ℝ) := by
    change scale j * (∑ m ∈ range (j + 1), weight m * q n j m) ≤ _
    have hsum : (∑ m ∈ range (j + 1), weight m * q n j m) ≤ (ell.factorial : ℝ) := by
      calc
        _ ≤ ∑ m ∈ range (j + 1), (ell.factorial : ℝ) * q n j m := by
          refine sum_le_sum fun m hm => ?_
          exact mul_le_mul_of_nonneg_right (hweight_le m)
            (hq n j m hj hjn (Nat.lt_succ_iff.mp (mem_range.mp hm)))
        _ = _ := by rw [← mul_sum, hmass n j hj hjn, mul_one]
    calc
      _ ≤ scale j * (ell.factorial : ℝ) := mul_le_mul_of_nonneg_left hsum (hscale_nonneg j)
      _ ≤ (1 / (j.factorial : ℝ)) * (ell.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (hscale_le hj) (by positivity)
      _ = _ := by rw [div_mul_eq_mul_div, one_mul]
  have hpoint {j : ℕ} (hj : ell ≤ j) :
      Tendsto (fun n => smallIntersectionKernel X a q n j) atTop (𝓝 (scale j)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (scale j * (ell.factorial : ℝ) * (j : ℝ)^2))
    filter_upwards [eventually_ge_atTop j] with n hjn
    rw [Real.dist_eq]
    change |scale j * (∑ m ∈ range (j + 1), weight m * q n j m) - scale j| ≤ _
    have hdiff :
        (∑ m ∈ range (j + 1), weight m * q n j m) - 1 =
          ∑ m ∈ range (j + 1), (weight m - 1) * q n j m := by
      simp only [sub_mul, one_mul, sum_sub_distrib, hmass n j hj hjn]
    have herror :
        |(∑ m ∈ range (j + 1), weight m * q n j m) - 1| ≤
          (ell.factorial : ℝ) * ((j : ℝ)^2 / (n : ℝ)) := by
      rw [hdiff]
      calc
        _ ≤ ∑ m ∈ range (j + 1), |(weight m - 1) * q n j m| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ range (j + 1), ((ell.factorial : ℝ) * (m : ℝ)) * q n j m := by
          refine sum_le_sum fun m hm => ?_
          have hqm := hq n j m hj hjn (Nat.lt_succ_iff.mp (mem_range.mp hm))
          rw [abs_mul, abs_of_nonneg hqm]
          exact mul_le_mul_of_nonneg_right (hweight_sub m) hqm
        _ = (ell.factorial : ℝ) * (∑ m ∈ range (j + 1), (m : ℝ) * q n j m) := by
          simp only [mul_sum, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmoment n j hj hjn) (by positivity)
    have hfactor :
        scale j * (∑ m ∈ range (j + 1), weight m * q n j m) - scale j =
          scale j * ((∑ m ∈ range (j + 1), weight m * q n j m) - 1) := by
      rw [mul_sub, mul_one]
    rw [hfactor, abs_mul, abs_of_nonneg (hscale_nonneg j)]
    calc
      _ ≤ scale j * ((ell.factorial : ℝ) * ((j : ℝ)^2 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left herror (hscale_nonneg j)
      _ = _ := by simp only [← mul_div_assoc, mul_assoc]
  refine ⟨hpoint le_rfl, ?_⟩
  let term (n j : ℕ) : ℝ :=
    if j ∈ Ico (ell + 1) n then smallIntersectionKernel X a q n j else 0
  have hterm (j : ℕ) : Tendsto (fun n => term n j) atTop
      (𝓝 (if ell < j then scale j else 0)) := by
    by_cases hj : ell < j
    · rw [ite_eq_left hj]
      refine (hpoint hj.le).congr' ?_
      filter_upwards [eventually_ge_atTop (j + 1)] with n hn
      have hmem : j ∈ Ico (ell + 1) n := mem_Ico.mpr ⟨hj, by omega⟩
      simp only [term, ite_eq_left hmem]
    · rw [ite_eq_right hj]
      have hz (n : ℕ) : term n j = 0 := by
        have hmem : j ∉ Ico (ell + 1) n := fun h => hj (mem_Ico.mp h).1
        simp only [term, ite_eq_right hmem]
      simpa only [hz] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
  have hmajorant : Summable (fun j : ℕ => (ell.factorial : ℝ) / (j.factorial : ℝ)) := by
    have hrecip : Summable (fun j : ℕ => 1 / (j.factorial : ℝ)) := by
      simpa only [one_pow] using Real.summable_pow_div_factorial 1
    simpa only [mul_one_div] using hrecip.mul_left (ell.factorial : ℝ)
  have hdom (n j : ℕ) : ‖term n j‖ ≤ (ell.factorial : ℝ) / (j.factorial : ℝ) := by
    by_cases hj : j ∈ Ico (ell + 1) n
    · obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
      have hEll : ell ≤ j := (Nat.le_succ ell).trans hlo
      simp only [term, ite_eq_left hj, Real.norm_eq_abs, abs_of_nonneg (hnonneg hEll hhi.le)]
      exact hbound hEll hhi.le
    · simp only [term, ite_eq_right hj, norm_zero]
      positivity
  have hlimit := tendsto_tsum_of_dominated_convergence hmajorant hterm (Eventually.of_forall hdom)
  have hrow (n : ℕ) : (∑' j, term n j) = ∑ j ∈ Ico (ell + 1) n, smallIntersectionKernel X a q n j := by
    rw [tsum_eq_sum (s := Ico (ell + 1) n) (fun j hj => by simp only [term, ite_eq_right hj])]
    exact sum_congr rfl (fun j hj => by simp only [term, ite_eq_left hj])
  simpa only [hrow, scale] using hlimit

private theorem choose_two_le_choose {n j : ℕ} (hlo : 2 ≤ j) (hhi : j + 2 ≤ n) :
    n.choose 2 ≤ n.choose j := by
  have half (k : ℕ) (hk : 2 ≤ k) : k ≤ n / 2 → n.choose 2 ≤ n.choose k := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih =>
      intro h
      have hk : k < n / 2 := by omega
      exact (ih hk.le).trans (Nat.choose_le_succ_of_lt_half_left hk)
  by_cases hj : j ≤ n / 2
  · exact half j hlo hj
  · rw [← Nat.choose_symm (show j ≤ n by omega)]
    exact half (n - j) (by omega) (by omega)

/-- The sum excludes the endpoint (j=n), whose summand would be (1). -/
private theorem sum_Ico_inv_choose_le (n : ℕ) :
    (∑ j ∈ Ico 2 n, (n.choose j : ℝ)⁻¹) ≤ 3 / (n : ℝ) := by
  by_cases hn : n ≤ 2
  · rw [Ico_eq_empty_of_le hn, sum_empty]
    positivity
  have hlast : n.choose (n - 1) = n :=
    (Nat.choose_symm (show 1 ≤ n by omega)).trans (Nat.choose_one_right n)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hprev : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    linarith
  have hc : 0 < (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    positivity
  have hrecip : (n.choose 2 : ℝ)⁻¹ = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [Nat.cast_choose_two, inv_div]
  have hcard : ((Ico 2 (n - 1)).card : ℝ) ≤ (n : ℝ) - 1 := by
    calc
      ((Ico 2 (n - 1)).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast Nat.sub_le (n - 1) 2
      _ = (n : ℝ) - 1 := by simp [Nat.cast_sub (show 1 ≤ n by omega)]
  have hsplit : Ico 2 n = insert (n - 1) (Ico 2 (n - 1)) := by
    rw [← Nat.Ico_succ_right_eq_insert_Ico (show 2 ≤ n - 1 by omega)]
    congr 1
    omega
  rw [hsplit, sum_insert (by simp), hlast]
  calc
    (n : ℝ)⁻¹ + ∑ j ∈ Ico 2 (n - 1), (n.choose j : ℝ)⁻¹
        ≤ (n : ℝ)⁻¹ + ∑ _j ∈ Ico 2 (n - 1), (n.choose 2 : ℝ)⁻¹ := by
      apply add_le_add_right
      apply sum_le_sum
      intro j hj
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
      apply inv_anti₀ hc
      exact_mod_cast choose_two_le_choose hlo (by omega)
    _ ≤ (n : ℝ)⁻¹ + ((n : ℝ) - 1) * (n.choose 2 : ℝ)⁻¹ := by
      rw [sum_const, nsmul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hc.le)) _
    _ = 3 / (n : ℝ) := by
      rw [hrecip]
      field_simp
      ring

/-- Weights bounded above by one and a later lower endpoint preserve the estimate. -/
private theorem sum_Ico_mul_inv_choose_le {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℝ}
    (hw : ∀ j, k ≤ j → w j ≤ 1) (n : ℕ) :
    (∑ j ∈ Ico k n, w j * (n.choose j : ℝ)⁻¹) ≤ 3 / (n : ℝ) := by
  have hsub : Ico k n ⊆ Ico 2 n := by
    intro j hj
    obtain ⟨hkj, hjn⟩ := mem_Ico.mp hj
    exact mem_Ico.mpr ⟨hk.trans hkj, hjn⟩
  calc
    (∑ j ∈ Ico k n, w j * (n.choose j : ℝ)⁻¹)
        ≤ ∑ j ∈ Ico k n, (n.choose j : ℝ)⁻¹ := by
      apply sum_le_sum
      intro j hj
      exact mul_le_of_le_one_left (by positivity) (hw j (mem_Ico.mp hj).1)
    _ ≤ ∑ j ∈ Ico 2 n, (n.choose j : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 3 / (n : ℝ) := sum_Ico_inv_choose_le n

private theorem tendsto_sum_Ico_mul_inv_choose {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℝ}
    (hw₀ : ∀ j, k ≤ j → 0 ≤ w j) (hw₁ : ∀ j, k ≤ j → w j ≤ 1) :
    Tendsto (fun n : ℕ => ∑ j ∈ Ico k n, w j * (n.choose j : ℝ)⁻¹) atTop (𝓝 0) := by
  refine squeeze_zero ?_ (sum_Ico_mul_inv_choose_le hk hw₁)
    (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
  intro n
  exact sum_nonneg (fun j hj => mul_nonneg (hw₀ j (mem_Ico.mp hj).1) (by positivity))

/-- The normalized diagonal in the overlap recurrence has the same bound and limit. -/
private theorem factorial_diagonal_bound_and_limit {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℕ}
    (ha : ∀ j, k ≤ j → a j ≤ j.factorial) :
    (∀ n : ℕ, (∑ j ∈ Ico k n, (a j : ℝ) * ((n - j).factorial : ℝ) /
      (n.factorial : ℝ)) ≤ 3 / (n : ℝ)) ∧
    Tendsto (fun n : ℕ => ∑ j ∈ Ico k n, (a j : ℝ) * ((n - j).factorial : ℝ) /
      (n.factorial : ℝ)) atTop (𝓝 0) := by
  let w (j : ℕ) : ℝ := (a j : ℝ) / (j.factorial : ℝ)
  have hw₀ (j : ℕ) : 0 ≤ w j := by
    dsimp [w]
    positivity
  have hw₁ (j : ℕ) (hj : k ≤ j) : w j ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (j.factorial : ℝ))).mpr
    exact_mod_cast ha j hj
  have hsum (n : ℕ) :
      (∑ j ∈ Ico k n, w j * (n.choose j : ℝ)⁻¹) =
      ∑ j ∈ Ico k n, (a j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ) := by
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n := (mem_Ico.mp hj).2.le
    have hfac : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hchoose : (n.choose j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hjn).ne'
    rw [← hfac]
    dsimp [w]
    field_simp
  constructor
  · intro n
    rw [← hsum]
    exact sum_Ico_mul_inv_choose_le hk hw₁ n
  · simpa only [hsum] using tendsto_sum_Ico_mul_inv_choose hk (fun j _ => hw₀ j) hw₁

end LimitEstimates

section Limit

private theorem overlapCount_le_factorial (X : Finset ℕ) (n : ℕ) :
    overlapCount X n ≤ n.factorial := by
  calc
    overlapCount X n ≤ Nat.card (Equiv.Perm (Fin n)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = n.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private theorem sum_normalized_multiplicity {X : Finset ℕ} {n j : ℕ} (hjn : j ≤ n)
    (hX : ∀ m ∈ X, m ≤ j) :
    (overlapCount X j : ℝ) * (∑ m ∈ X, (overlapMultiplicity n j m : ℝ)) /
        (n.factorial : ℝ) =
      smallIntersectionKernel X (overlapCount X) hypergeometricQ n j := by
  have hfilter : ((range (j + 1)).filter fun m => m ∈ X) = X := by
    ext m
    simp only [mem_filter, mem_range, Nat.lt_succ_iff]
    exact and_iff_right_of_imp (hX m)
  simp only [smallIntersectionKernel, ite_mul, zero_mul, ← sum_filter, hfilter]
  calc
    _ = ∑ m ∈ X, (overlapCount X j : ℝ) *
        ((overlapMultiplicity n j m : ℝ) / (n.factorial : ℝ)) := by
      rw [mul_div_assoc, sum_div, mul_sum]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [overlapMultiplicity_normalized n j m (hX m hm) hjn]
      ring

private theorem normalized_weight_at_anchor {X : Finset ℕ} {n j : ℕ} (hjn : j ≤ n)
    (hX : ∀ m ∈ X, m ≤ j) (hj : j ∈ X) :
    (overlapCount X j : ℝ) * (overlapWeight X n j : ℝ) / (n.factorial : ℝ) =
      smallIntersectionKernel X (overlapCount X) hypergeometricQ n j := by
  simp only [overlapWeight, insert_eq_of_mem hj, Nat.cast_sum]
  exact sum_normalized_multiplicity hjn hX

private theorem normalized_weight_above_anchor {X : Finset ℕ} {n j : ℕ} (hjn : j ≤ n)
    (hX : ∀ m ∈ X, m ≤ j) (hj : j ∉ X) :
    (overlapCount X j : ℝ) * (overlapWeight X n j : ℝ) / (n.factorial : ℝ) =
      smallIntersectionKernel X (overlapCount X) hypergeometricQ n j +
        (overlapCount X j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ) := by
  have hself : overlapMultiplicity n j j = (n - j).factorial := by
    simp [overlapMultiplicity]
  rw [overlapWeight, sum_insert hj, hself]
  simp only [Nat.cast_add, Nat.cast_sum, mul_add, add_div, sum_normalized_multiplicity hjn hX]
  exact add_comm _ _

/-- For every finite prescribed overlap set containing zero and one, the
probability of exactly that set together with the full size has the stated limit.
The infinite sum is indexed over `j > ell` via its indicator on `ℕ`. -/
private theorem overlapCount_tendsto (X : Finset ℕ) (hzero : 0 ∈ X) (hone : 1 ∈ X) :
    let ell := X.max' ⟨0, hzero⟩
    Tendsto (fun n : ℕ => (overlapCount X n : ℝ) / (n.factorial : ℝ)) atTop
      (𝓝 ((overlapCount X ell : ℝ) / (ell.factorial : ℝ)^2 -
        ∑' j : ℕ, if ell < j then (overlapCount X j : ℝ) / (j.factorial : ℝ)^2 else 0)) := by
  dsimp only
  let hnonempty : X.Nonempty := ⟨0, hzero⟩
  let ell := X.max' hnonempty
  let a := overlapCount X
  let kernel := smallIntersectionKernel X a hypergeometricQ
  have hX : ∀ m ∈ X, m ≤ ell := fun m hm => X.le_max' m hm
  have hell : ell ∈ X := X.max'_mem hnonempty
  have htwo : 2 ≤ ell + 1 := Nat.succ_le_succ (hX 1 hone)
  have ha : ∀ j, a j ≤ j.factorial := overlapCount_le_factorial X
  obtain ⟨hAnchor, hTail⟩ := smallIntersectionKernel_limits (a := a) (q := hypergeometricQ)
    hzero hX (fun j _ => ha j) (fun n j m _ _ _ => hypergeometricQ_nonneg n j m)
    (fun _ _ _ hjn => hypergeometricQ_mass hjn)
    (fun _ _ _ hjn => (hypergeometricQ_first_moment hjn).le)
  have hDiagonal := (factorial_diagonal_bound_and_limit htwo (fun j _ => ha j)).2
  have hnormalized :
      (fun n => kernel n ell -
        ((∑ j ∈ Ico (ell + 1) n, kernel n j) +
          ∑ j ∈ Ico (ell + 1) n, (a j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ)))
      =ᶠ[atTop] (fun n => (a n : ℝ) / (n.factorial : ℝ)) := by
    filter_upwards [eventually_ge_atTop ell] with n hn
    have hinterval : Ioo ell n = Ico (ell + 1) n := by
      ext j
      simp only [mem_Ioo, mem_Ico, Nat.succ_le_iff]
    have hNat : a n + (∑ j ∈ Ico (ell + 1) n, a j * overlapWeight X n j) =
        a ell * overlapWeight X n ell := by
      rw [← hinterval]
      exact overlapCount_recurrence X hnonempty hn
    have hReal : (a n : ℝ) +
        (∑ j ∈ Ico (ell + 1) n, (a j : ℝ) * (overlapWeight X n j : ℝ)) =
        (a ell : ℝ) * (overlapWeight X n ell : ℝ) := by
      exact_mod_cast hNat
    have hAnchorEq : (a ell : ℝ) * (overlapWeight X n ell : ℝ) / (n.factorial : ℝ) =
        kernel n ell := normalized_weight_at_anchor hn hX hell
    have hTailEq :
        (∑ j ∈ Ico (ell + 1) n,
          (a j : ℝ) * (overlapWeight X n j : ℝ) / (n.factorial : ℝ)) =
        (∑ j ∈ Ico (ell + 1) n, kernel n j) +
          ∑ j ∈ Ico (ell + 1) n, (a j : ℝ) * ((n - j).factorial : ℝ) / (n.factorial : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
      exact normalized_weight_above_anchor hhi.le
        (fun m hm => (hX m hm).trans (Nat.le_of_succ_le hlo))
        (fun hjX => (Nat.not_succ_le_self ell) (hlo.trans (hX j hjX)))
    have hdiv := congrArg (fun r : ℝ => r / (n.factorial : ℝ)) hReal
    simp only [add_div, sum_div, hAnchorEq, hTailEq] at hdiv
    exact (eq_sub_of_add_eq hdiv).symm
  simpa only [add_zero] using (hAnchor.sub (hTail.add hDiagonal)).congr' hnormalized

end Limit

/-- For a finite set `X` containing zero and one, the exact overlap counts
satisfy the first-later-overlap recurrence at every size from `max X` onward.
Their probabilities converge to the normalized anchor count minus the
factorial-square tail. -/
theorem result (X : Finset ℕ) (hzero : 0 ∈ X) (hone : 1 ∈ X) :
    let ℓ := X.max' ⟨0, hzero⟩
    (∀ n : ℕ, ℓ ≤ n →
      overlapCount X n + (∑ j ∈ Ioo ℓ n, overlapCount X j * overlapWeight X n j) =
        overlapCount X ℓ * overlapWeight X n ℓ) ∧
    Tendsto (fun n : ℕ => (overlapCount X n : ℝ) / (n.factorial : ℝ)) atTop
      (𝓝 ((overlapCount X ℓ : ℝ) / (ℓ.factorial : ℝ)^2 -
        ∑' j : ℕ, if ℓ < j then (overlapCount X j : ℝ) / (j.factorial : ℝ)^2 else 0)) :=
  ⟨fun _ hn => overlapCount_recurrence X ⟨0, hzero⟩ hn, overlapCount_tendsto X hzero hone⟩

end D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps
