/- GID: D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Perm]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.claim; result=D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.result; claim=D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.claim
   digest: Two disjoint dual forks refute Mitrović’s automorphism formula for compatibility fibers. -/

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sublists
import Mathlib.Order.Defs.Unbundled

/-! Mitrović, *Linear function of a poset*, arXiv:2504.20975v1, Conjecture 5.3. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Poset.MitrovicConjectureFiveThreeRefutation

universe u

private abbrev Cuts (n : ℕ) := Finset (Fin (n - 1))

/-- A cut at index c follows the position c. Positions and cuts are zero-based. -/
private def SameBlock {n : ℕ} (T : Cuts n) (i j : Fin n) : Prop :=
  ∀ c ∈ T, (i.val ≤ c.val ↔ j.val ≤ c.val)

private theorem sameBlock_equivalence {n : ℕ} (T : Cuts n) : Equivalence (SameBlock T) where
  refl _ _ _ := Iff.rfl
  symm h c hc := (h c hc).symm
  trans hij hjk c hc := (hij c hc).trans (hjk c hc)

private theorem sameBlock_iff_no_cut {n : ℕ} {T : Cuts n} {i j : Fin n} (hij : i ≤ j) :
    SameBlock T i j ↔ ¬ ∃ c ∈ T, i.val ≤ c.val ∧ c.val < j.val := by
  constructor
  · rintro h ⟨c, hc, hi, hj⟩
    exact (Nat.not_le_of_gt hj) ((h c hc).mp hi)
  · intro h c hc
    exact ⟨fun hi => Nat.le_of_not_gt (fun hj => h ⟨c, hc, hi, hj⟩),
      fun hj => Nat.le_trans hij hj⟩

private abbrev BlockPosition {n : ℕ} (T : Cuts n) (a : Fin n) :=
  {i : Fin n // SameBlock T a i}

private abbrev InducedBlock {n : ℕ} {α : Type u} (ω : Fin n ≃ α) (T : Cuts n) (a : Fin n) :=
  {x : α // SameBlock T a (ω.symm x)}

/-- The bijective listing restricted to a consecutive block and its induced subposet. -/
private def blockListing {n : ℕ} {α : Type u} (ω : Fin n ≃ α) (T : Cuts n) (a : Fin n) :
    BlockPosition T a ≃ InducedBlock ω T a where
  toFun i := ⟨ω i.val, by simpa only [Equiv.symm_apply_apply] using i.property⟩
  invFun x := ⟨ω.symm x.val, x.property⟩
  left_inv i := Subtype.ext (ω.symm_apply_apply i.val)
  right_inv x := Subtype.ext (ω.apply_symm_apply x.val)

/-- Every consecutive induced block is listed in a linear extension of its order. -/
private def Compatible {n : ℕ} {α : Type u} (r : α → α → Prop) (ω : Fin n ≃ α)
    (T : Cuts n) : Prop :=
  ∀ (a : Fin n) (i j : BlockPosition T a), i.val < j.val →
    ¬ r (blockListing ω T a j).val (blockListing ω T a i).val

/-- Every reversed pair is separated by an internal cut. -/
private def Hits {n : ℕ} {α : Type u} (r : α → α → Prop) (ω : Fin n ≃ α)
    (T : Cuts n) : Prop :=
  ∀ i j : Fin n, i < j → r (ω j) (ω i) →
    ∃ c ∈ T, i.val ≤ c.val ∧ c.val < j.val

private theorem compatible_iff_hits {n : ℕ} {α : Type u} (r : α → α → Prop)
    (ω : Fin n ≃ α) (T : Cuts n) : Compatible r ω T ↔ Hits r ω T := by
  classical
  constructor
  · intro h i j hij hr
    by_contra hmiss
    have hsame := (sameBlock_iff_no_cut (le_of_lt hij)).mpr hmiss
    exact h i ⟨i, (sameBlock_equivalence T).refl i⟩ ⟨j, hsame⟩ hij hr
  · intro h a i j hij hr
    have hsame := (sameBlock_equivalence T).trans ((sameBlock_equivalence T).symm i.property)
      j.property
    exact (sameBlock_iff_no_cut (le_of_lt hij)).mp hsame (h i.val j.val hij hr)

private noncomputable def compatibleCuts {n : ℕ} {α : Type u}
    (r : α → α → Prop) (ω : Fin n ≃ α) : Finset (Cuts n) :=
  @Finset.filter _ (Compatible r ω) (Classical.decPred _) Finset.univ

/-- Order automorphisms are the permutations preserving and reflecting the order. -/
private noncomputable def automorphisms {n : ℕ} (r : Fin n → Fin n → Prop) :
    Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (fun f => ∀ x y, r (f x) (f y) ↔ r x y) (Classical.decPred _) Finset.univ

private noncomputable def fiber {n : ℕ} (r : Fin n → Fin n → Prop) (ω : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (fun τ => compatibleCuts r τ = compatibleCuts r ω)
    (Classical.decPred _) Finset.univ

private noncomputable def fiberSizes {n : ℕ} (r : Fin n → Fin n → Prop) : Finset ℕ := by
  classical
  exact Finset.univ.image fun ω => (fiber r ω).card

private theorem fiberSizes_nonempty {n : ℕ} (r : Fin n → Fin n → Prop) :
    (fiberSizes r).Nonempty :=
  ⟨(fiber r (Equiv.refl _)).card, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩

/-- Conjecture 5.3 for finite posets, relabelled by their cardinality. -/
def claim : Prop :=
  ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [IsPartialOrder (Fin n) r],
    (automorphisms r).card = (fiberSizes r).min' (fiberSizes_nonempty r)

private def arrow (x y : Fin 6) : Prop :=
  (x = 0 ∧ (y = 4 ∨ y = 5)) ∨ ((x = 1 ∨ x = 2) ∧ y = 3)

private instance : DecidableRel arrow := fun x y => by unfold arrow; infer_instance

private def forkOrder (x y : Fin 6) : Prop := x = y ∨ arrow x y

private instance : DecidableRel forkOrder := fun x y => by unfold forkOrder; infer_instance

private theorem forkTrans : ∀ x y z, forkOrder x y → forkOrder y z → forkOrder x z := by
  decide +kernel

private theorem forkAntisymm : ∀ x y, forkOrder x y → forkOrder y x → x = y := by
  decide +kernel

private theorem forkPartialOrder : IsPartialOrder (Fin 6) forkOrder where
  refl _ := Or.inl rfl
  trans := forkTrans
  antisymm := forkAntisymm

private abbrev Listing := Equiv.Perm (Fin 6)

private def listings : List Listing := permsOfList (List.finRange 6)

private theorem listings_nodup : listings.Nodup := nodup_permsOfList (List.nodup_finRange 6)

private def listingSet : Finset Listing := ⟨↑listings, listings_nodup⟩

private theorem listingSet_eq_univ : listingSet = Finset.univ := by
  ext ω
  simp only [Finset.mem_univ, iff_true]
  exact mem_permsOfList_of_mem fun x _ => List.mem_finRange x

private def preservesOrder (f : Listing) : Prop := ∀ x y, forkOrder (f x) (f y) ↔ forkOrder x y

private instance (f : Listing) : Decidable (preservesOrder f) := by
  unfold preservesOrder
  infer_instance

private theorem automorphisms_count : (automorphisms forkOrder).card = 4 := by
  have heq : automorphisms forkOrder = listingSet.filter preservesOrder := by
    ext f
    simp [automorphisms, preservesOrder, listingSet_eq_univ]
  rw [heq]
  change (listings.filter (fun f => decide (preservesOrder f))).length = 4
  decide +kernel

private def cutSets : List (Cuts 6) := (List.finRange 5).sublists.map List.toFinset

private theorem mem_cutSets : ∀ T : Cuts 6, T ∈ cutSets := by decide +kernel

/-- A chosen cut separates a reversed arrow. Forward arrows need no cut. -/
private def separated (T : Cuts 6) (lower upper : Fin 6) : Prop :=
  upper < lower → ∃ c ∈ T, upper.val ≤ c.val ∧ c.val < lower.val

private instance (T : Cuts 6) (lower upper : Fin 6) :
    Decidable (separated T lower upper) := by unfold separated; infer_instance

private def cutCompatible (ω : Listing) (T : Cuts 6) : Bool :=
  let p := ω.symm
  decide (separated T (p 0) (p 4)) && decide (separated T (p 0) (p 5)) &&
    decide (separated T (p 1) (p 3)) && decide (separated T (p 2) (p 3))

private def signature (ω : Listing) : List Bool := cutSets.map (cutCompatible ω)

private theorem hits_iff_separated (ω : Listing) (T : Cuts 6) :
    Hits forkOrder ω T ↔
      separated T (ω.symm 0) (ω.symm 4) ∧ separated T (ω.symm 0) (ω.symm 5) ∧
      separated T (ω.symm 1) (ω.symm 3) ∧ separated T (ω.symm 2) (ω.symm 3) := by
  constructor
  · intro h
    have edge (x y : Fin 6) (hxy : arrow x y) : separated T (ω.symm x) (ω.symm y) := by
      intro hrev
      exact h _ _ hrev (by
        simpa only [Equiv.apply_symm_apply] using (show forkOrder x y from Or.inr hxy))
    exact ⟨edge 0 4 (by decide), edge 0 5 (by decide), edge 1 3 (by decide),
      edge 2 3 (by decide)⟩
  · rintro ⟨h04, h05, h13, h23⟩ i j hij (heq | hArrow)
    · exact (ne_of_lt hij (ω.injective heq).symm).elim
    · have edge (x y : Fin 6) (hx : ω j = x) (hy : ω i = y)
          (h : separated T (ω.symm x) (ω.symm y)) :
          ∃ c ∈ T, i.val ≤ c.val ∧ c.val < j.val := by
        subst x
        subst y
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
        exact h hij
      rcases hArrow with ⟨hx, hy | hy⟩ | ⟨hx | hx, hy⟩
      · exact edge 0 4 hx hy h04
      · exact edge 0 5 hx hy h05
      · exact edge 1 3 hx hy h13
      · exact edge 2 3 hx hy h23

private theorem cutCompatible_eq_true (ω : Listing) (T : Cuts 6) :
    cutCompatible ω T = true ↔ Compatible forkOrder ω T := by
  rw [compatible_iff_hits, hits_iff_separated]
  simp only [cutCompatible, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem signature_eq_iff (ω τ : Listing) :
    signature ω = signature τ ↔ compatibleCuts forkOrder ω = compatibleCuts forkOrder τ := by
  simp only [signature, List.map_inj_left, Finset.ext_iff, compatibleCuts, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h T
    have hT := Bool.eq_iff_iff.mp (h T (mem_cutSets T))
    rwa [cutCompatible_eq_true, cutCompatible_eq_true] at hT
  · intro h T _
    apply Bool.eq_iff_iff.mpr
    rw [cutCompatible_eq_true, cutCompatible_eq_true]
    exact h T

private def signatures : List (List Bool) := listings.map signature

private theorem signature_counts :
    signatures.eraseDups.all (fun s => 8 ≤ signatures.count s) = true := by
  decide +kernel

private theorem fiber_count (ω : Listing) : (fiber forkOrder ω).card = signatures.count (signature ω) := by
  have heq : fiber forkOrder ω = listingSet.filter (fun τ => signature τ = signature ω) := by
    ext τ
    simp [fiber, listingSet_eq_univ, signature_eq_iff]
  rw [heq]
  change (listings.filter (fun τ => decide (signature τ = signature ω))).length = _
  rw [signatures, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  simp only [Bool.beq_eq_decide_eq]
  rfl

private theorem fiber_lower_bound (ω : Listing) : 8 ≤ (fiber forkOrder ω).card := by
  rw [fiber_count]
  have hmem : signature ω ∈ signatures := List.mem_map.mpr
    ⟨ω, mem_permsOfList_of_mem fun x _ => List.mem_finRange x, rfl⟩
  simpa only [decide_eq_true_eq] using
    (List.all_eq_true.mp signature_counts) _ (List.mem_eraseDups.mpr hmem)

private theorem least_fiber_size :
    (fiberSizes forkOrder).min' (fiberSizes_nonempty forkOrder) = 8 := by
  apply le_antisymm
  · have hw : (fiber forkOrder (Equiv.swap 0 4)).card = 8 := by
      rw [fiber_count]
      decide +kernel
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨Equiv.swap 0 4, Finset.mem_univ _, hw⟩
  · apply Finset.le_min'
    intro k hk
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hk
    exact fiber_lower_bound ω

/-- The dual forks have four automorphisms and a smallest compatibility fiber of eight listings. -/
theorem result : ¬ claim := by
  intro h
  have heq := @h 6 forkOrder forkPartialOrder
  rw [automorphisms_count, least_fiber_size] at heq
  exact (by decide : (4 : ℕ) ≠ 8) heq

end D5.S3.Combinatorics.Poset.MitrovicConjectureFiveThreeRefutation
