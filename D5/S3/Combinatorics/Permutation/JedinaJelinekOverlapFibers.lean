/- GID: D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Pattern restrictions and cardinalities of fibers of a common admissible-overlap pattern. -/

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-! Completion counts for the common pattern on the first positions and the smallest values. -/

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

noncomputable def prefixPattern {n j : ℕ} (π : Equiv.Perm (Fin n)) (h : j ≤ n) :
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

section CommonPatterns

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

theorem mem_admissibleOverlaps {n k : ℕ} {π : Equiv.Perm (Fin n)} :
    k ∈ admissibleOverlaps π ↔ ∃ h : k ≤ n, smallestPattern π h = prefixPattern π h := by
  simp only [admissibleOverlaps, Finset.mem_filter, Finset.mem_Iic]
  exact and_iff_right_of_imp fun ⟨h, _⟩ => h

theorem mem_admissibleOverlaps_iff {n k : ℕ} (π : Equiv.Perm (Fin n)) (h : k ≤ n) :
    k ∈ admissibleOverlaps π ↔ smallestPattern π h = prefixPattern π h := by
  rw [mem_admissibleOverlaps]
  exact ⟨fun ⟨_, equal⟩ => equal, fun equal => ⟨h, equal⟩⟩

theorem self_mem_admissibleOverlaps {n : ℕ} (π : Equiv.Perm (Fin n)) :
    n ∈ admissibleOverlaps π := by
  rw [mem_admissibleOverlaps_iff π le_rfl, (full_patterns π).1, (full_patterns π).2]

/-- A common size-`j` pattern retains exactly the admissible overlaps through `j`. -/
theorem admissibleOverlaps_common_pattern {n j : ℕ} (π : Equiv.Perm (Fin n))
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
def overlapMultiplicity (n j m : ℕ) : ℕ :=
  (n - j).choose (j - m) ^ 2 * (n - j - (j - m)).factorial

theorem card_eq_sum_card_fibers {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm

abbrev CommonPatternFiber {n j : ℕ} (hjn : j ≤ n) (ρ : Equiv.Perm (Fin j)) :=
  {π : Equiv.Perm (Fin n) // prefixPattern π hjn = ρ ∧ smallestPattern π hjn = ρ}

theorem card_commonPatternFiber {n j : ℕ} (hjn : j ≤ n) (ρ : Equiv.Perm (Fin j)) :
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

end CommonPatterns

end D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps
