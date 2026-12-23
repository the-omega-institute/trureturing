/- GID: D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.claim; result=D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.result; claim=D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets.claim
   digest: Ordered hook partitions admit Fang–Xia counterexamples in every degree at least four. -/

/- admission_basis: open-problem-resolution (#41346; Refuted) -/

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fang–Xia Conjecture 4.2

Fang and Xia, *Tiling the symmetric group by transpositions*, arXiv:2506.00360v3.
The conjecture uses ordered set partitions of hook shape and the uniform positive
multiplicity of Definition 1.3. For each degree at least four, the counterexample
takes the even permutations fixing a distinguished point and the odd permutations
moving it.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutation.FangXiaTransitiveSubsets

open Equiv (Perm)

/-- An ordered set partition of `Fin n` with shape `(n - k, 1^k)`. -/
structure HookPartition (n k : ℕ) where
  head : Finset (Fin n)
  singletonBlock : Fin k → Finset (Fin n)
  head_card : head.card = n - k
  head_nonempty : head.Nonempty
  singleton_card : ∀ i, (singletonBlock i).card = 1
  head_disjoint : ∀ i, Disjoint head (singletonBlock i)
  singletons_disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (singletonBlock i) (singletonBlock j)
  cover : ∀ a, a ∈ head ∨ ∃ i, a ∈ singletonBlock i

namespace HookPartition

variable {n k : ℕ}

private noncomputable def singletonPoint (p : HookPartition n k) (i : Fin k) : Fin n :=
  Classical.choose (Finset.card_eq_one.mp (p.singleton_card i))

private theorem singleton_eq_point (p : HookPartition n k) (i : Fin k) :
    p.singletonBlock i = {p.singletonPoint i} :=
  Classical.choose_spec (Finset.card_eq_one.mp (p.singleton_card i))

/-- Read the unique point of each subsequent block, in order. -/
private noncomputable def toEmbedding (p : HookPartition n k) : Fin k ↪ Fin n where
  toFun := p.singletonPoint
  inj' := by
    intro i j h
    by_contra hij
    have hmem (l : Fin k) : p.singletonPoint l ∈ p.singletonBlock l := by
      rw [p.singleton_eq_point l]
      exact Finset.mem_singleton_self _
    have hj : p.singletonPoint i ∈ p.singletonBlock j := by
      rw [h]
      exact hmem j
    exact Finset.disjoint_left.mp (p.singletons_disjoint hij) (hmem i) hj

private theorem singleton_eq (p : HookPartition n k) (i : Fin k) :
    p.singletonBlock i = {p.toEmbedding i} :=
  p.singleton_eq_point i

/-- Disjointness and coverage force the first block to be the complement. -/
private theorem head_eq_complement (p : HookPartition n k) :
    p.head = Finset.univ \ Finset.univ.map p.toEmbedding := by
  apply Finset.ext
  intro a
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro ha hmap
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmap
    apply Finset.disjoint_left.mp (p.head_disjoint i) ha
    rw [p.singleton_eq i]
    exact Finset.mem_singleton.mpr hi.symm
  · intro ha
    rcases p.cover a with hhead | ⟨i, hi⟩
    · exact hhead
    · rw [p.singleton_eq i] at hi
      exfalso
      exact ha (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, (Finset.mem_singleton.mp hi).symm⟩)

/-- A permutation sends each block to the target block in the same position. -/
def Sends (g : Equiv.Perm (Fin n)) (p q : HookPartition n k) : Prop :=
  p.head.map g.toEmbedding = q.head ∧
    ∀ i, (p.singletonBlock i).map g.toEmbedding = q.singletonBlock i

private theorem sends_iff_apply (g : Equiv.Perm (Fin n)) (p q : HookPartition n k) :
    Sends g p q ↔ ∀ i, g (p.toEmbedding i) = q.toEmbedding i := by
  unfold Sends
  constructor
  · intro h i
    have hi := h.2 i
    rw [p.singleton_eq i, q.singleton_eq i, Finset.map_singleton] at hi
    exact Finset.singleton_inj.mp hi
  · intro h
    have he : p.toEmbedding.trans g.toEmbedding = q.toEmbedding :=
      Function.Embedding.ext h
    refine ⟨?_, ?_⟩
    · rw [p.head_eq_complement, q.head_eq_complement, Finset.map_sdiff,
        Finset.map_univ_equiv, Finset.map_map, he]
    · intro i
      rw [p.singleton_eq i, q.singleton_eq i, Finset.map_singleton,
        Equiv.toEmbedding_apply, h i]

end HookPartition

/-- Fang–Xia, arXiv:2506.00360v3, Conjecture 4.2 with the ordered set partitions
and the common positive multiplicity of Definition 1.3. -/
def claim : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ Y : Set (Equiv.Perm (Fin n)),
    (∃ r : ℕ, 0 < r ∧ ∀ source target : HookPartition n ((n - 2) / 2),
      Nat.card {g : Equiv.Perm (Fin n) // g ∈ Y ∧ HookPartition.Sends g source target} = r) →
    Y = (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n))) ∨ Y = Set.univ

/-- The full fiber of permutations with the prescribed images. -/
private abbrev FullFiber {n k : ℕ} (source target : Fin k ↪ Fin n) :=
  {σ : Perm (Fin n) // ∀ i, σ (source i) = target i}

/-- The completions in `Y` of a prescribed tuple map. -/
private abbrev TupleFiber {n k : ℕ} (Y : Set (Perm (Fin n))) (source target : Fin k ↪ Fin n) :=
  {σ : FullFiber source target // σ.val ∈ Y}

/-- The same positive multiplicity applies to every ordered pair of injective tuples. -/
private def IsKTransitive {n : ℕ} (k : ℕ) (Y : Set (Perm (Fin n))) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ source target : Fin k ↪ Fin n, Nat.card (TupleFiber Y source target) = r

/-- The even permutations fixing `p` together with the odd permutations moving `p`. -/
private def paritySubset {n : ℕ} (p : Fin n) : Set (Perm (Fin n)) :=
  {σ | (Perm.sign σ = 1 ∧ σ p = p) ∨ (Perm.sign σ = -1 ∧ σ p ≠ p)}

private theorem fullFiber_card_pos {n k : ℕ} (source target : Fin k ↪ Fin n) :
    0 < Nat.card (FullFiber source target) := by
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair source target source.injective target.injective
  exact Nat.card_pos_iff.mpr ⟨⟨⟨σ, hσ⟩⟩, inferInstance⟩

private theorem fullFiber_card_eq {n k : ℕ}
    (source target source' target' : Fin k ↪ Fin n) :
    Nat.card (FullFiber source target) = Nat.card (FullFiber source' target') := by
  obtain ⟨α, hα⟩ :=
    Perm.exists_extending_pair source source' source.injective source'.injective
  obtain ⟨β, hβ⟩ :=
    Perm.exists_extending_pair target target' target.injective target'.injective
  let transport := (Equiv.mulRight α⁻¹).trans (Equiv.mulLeft β)
  refine Nat.card_congr (transport.subtypeEquiv ?_)
  intro σ
  change (∀ i, σ (source i) = target i) ↔ ∀ i, (β * (σ * α⁻¹)) (source' i) = target' i
  apply forall_congr'
  intro i
  have hinv : α⁻¹ (source' i) = source i := by
    rw [← hα i]
    exact α.symm_apply_apply (source i)
  rw [Perm.mul_apply, Perm.mul_apply, hinv, ← hβ i]
  exact β.injective.eq_iff.symm

private theorem exists_two_outside {n k : ℕ} (p : Fin n) (source : Fin k ↪ Fin n)
    (hk : k + 3 ≤ n) :
    ∃ a b : Fin n, a ≠ b ∧ a ∉ Set.range source ∪ {p} ∧ b ∉ Set.range source ∪ {p} := by
  let forbidden := insert p (Finset.univ.map source)
  have hcard : forbidden.card ≤ k + 1 := by
    simpa only [forbidden, Finset.card_map, Finset.card_univ, Fintype.card_fin] using
      Finset.card_insert_le p (Finset.univ.map source)
  have hfree : 1 < (forbiddenᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hmem (x : Fin n) : x ∈ forbidden ↔ x ∈ Set.range source ∪ {p} := by
    simp only [forbidden, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
      Set.mem_union, Set.mem_range, Set.mem_singleton_iff, or_comm]
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hfree
  exact ⟨a, b, hab, fun h => Finset.mem_compl.mp ha ((hmem a).mpr h),
    fun h => Finset.mem_compl.mp hb ((hmem b).mpr h)⟩

private theorem mul_swap_mem_paritySubset_iff {n : ℕ} (p a b : Fin n)
    (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b) (σ : Perm (Fin n)) :
    σ * Equiv.swap a b ∈ paritySubset p ↔ σ ∉ paritySubset p := by
  have hfix : (σ * Equiv.swap a b) p = σ p := by
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpa hpb]
  have hneg : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [paritySubset, Set.mem_ofPred_eq, hfix, Perm.sign_mul, Perm.sign_swap hab]
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs
  · simp only [hs, one_mul, hneg, hneg.symm, false_and, true_and, false_or, or_false]
  · simp only [hs, Int.units_mul_self, hneg, hneg.symm, false_and, true_and, false_or, or_false,
      not_not]

private theorem fullFiber_card_eq_two_mul {n k : ℕ} (p : Fin n) (hk : k + 3 ≤ n)
    (source target : Fin k ↪ Fin n) :
    Nat.card (FullFiber source target) =
      2 * Nat.card (TupleFiber (paritySubset p) source target) := by
  classical
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two_outside p source hk
  have hsa (i : Fin k) : source i ≠ a := fun h => ha (Or.inl ⟨i, h⟩)
  have hsb (i : Fin k) : source i ≠ b := fun h => hb (Or.inl ⟨i, h⟩)
  have hpa : p ≠ a := fun h => ha (Or.inr h.symm)
  have hpb : p ≠ b := fun h => hb (Or.inr h.symm)
  let flip : FullFiber source target → FullFiber source target := fun σ =>
    ⟨σ.val * Equiv.swap a b, fun i => by
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hsa i) (hsb i)]
      exact σ.property i⟩
  have hinvol : Function.Involutive flip := by
    intro σ
    apply Subtype.ext
    change (σ.val * Equiv.swap a b) * Equiv.swap a b = σ.val
    exact Equiv.mul_swap_mul_self a b σ.val
  let selected (σ : FullFiber source target) : Prop := σ.val ∈ paritySubset p
  let pair : {σ // ¬selected σ} ≃ {σ // selected σ} :=
    (hinvol.toPerm flip).subtypeEquiv fun σ =>
      (mul_swap_mem_paritySubset_iff p a b hab hpa hpb σ.val).symm
  let split : FullFiber source target ≃ Bool × TupleFiber (paritySubset p) source target :=
    (Equiv.sumCompl selected).symm.trans
      ((Equiv.sumCongr (Equiv.refl _) pair).trans (Equiv.boolProdEquivSum _).symm)
  have hbool : Nat.card Bool = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool
  calc
    Nat.card (FullFiber source target) =
        Nat.card (Bool × TupleFiber (paritySubset p) source target) := Nat.card_congr split
    _ = 2 * Nat.card (TupleFiber (paritySubset p) source target) := by rw [Nat.card_prod, hbool]

private theorem paritySubset_isKTransitive {n k : ℕ} (p : Fin n) (hk : k + 3 ≤ n) :
    IsKTransitive k (paritySubset p) := by
  let reference : Fin k ↪ Fin n := Fin.castLEEmb (by omega)
  have hhalf := fullFiber_card_eq_two_mul p hk reference reference
  have hpos := fullFiber_card_pos reference reference
  refine ⟨Nat.card (TupleFiber (paritySubset p) reference reference), by omega, ?_⟩
  intro source target
  have hhalf' := fullFiber_card_eq_two_mul p hk source target
  have huniform := fullFiber_card_eq source target reference reference
  omega

/-- Every `n ≥ 4` admits a counterexample at the conjectured transitivity. -/
private theorem counterexample (n : ℕ) (hn : 4 ≤ n) :
    ∃ Y : Set (Perm (Fin n)), IsKTransitive ((n - 2) / 2) Y ∧
      Y ≠ (alternatingGroup (Fin n) : Set (Perm (Fin n))) ∧ Y ≠ Set.univ := by
  let p : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨1, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  have hpa : p ≠ a := by simp [p, a, Fin.ext_iff]
  have hpb : p ≠ b := by simp [p, b, Fin.ext_iff]
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hneg : (-1 : ℤˣ) ≠ 1 := by decide
  have hmoving : Equiv.swap p a ∈ paritySubset p := by
    exact Or.inr ⟨Perm.sign_swap hpa, by simpa only [Equiv.swap_apply_left] using hpa.symm⟩
  have hfixing : Equiv.swap a b ∉ paritySubset p := by
    rintro (⟨hs, _⟩ | ⟨_, hm⟩)
    · exact hneg ((Perm.sign_swap hab).symm.trans hs)
    · exact hm (Equiv.swap_apply_of_ne_of_ne hpa hpb)
  refine ⟨paritySubset p, paritySubset_isKTransitive p (by omega), ?_, ?_⟩
  · intro hY
    have halt : Equiv.swap p a ∈ alternatingGroup (Fin n) := by
      simpa only [hY, SetLike.mem_coe] using hmoving
    exact hneg ((Perm.sign_swap hpa).symm.trans (Perm.mem_alternatingGroup.mp halt))
  · intro hY
    exact hfixing (hY.symm ▸ Set.mem_univ (Equiv.swap a b))

private theorem partitionFiber_card_eq {n k : ℕ}
    (Y : Set (Equiv.Perm (Fin n))) (source target : HookPartition n k) :
    Nat.card {g : Equiv.Perm (Fin n) // g ∈ Y ∧ HookPartition.Sends g source target} =
      Nat.card (TupleFiber Y source.toEmbedding target.toEmbedding) := by
  exact Nat.card_congr
    { toFun := fun g =>
        ⟨⟨g.val, (HookPartition.sends_iff_apply g.val source target).mp g.property.2⟩,
          g.property.1⟩
      invFun := fun g =>
        ⟨g.val.val, g.property,
          (HookPartition.sends_iff_apply g.val.val source target).mpr g.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The counterexample at degree `max N 4` defeats any proposed threshold `N`. -/
theorem result : ¬ claim := by
  rintro ⟨N, hN⟩
  let n := max N 4
  have hn : 4 ≤ n := le_max_right N 4
  obtain ⟨Y, ⟨r, hr, hcount⟩, hAlt, hSym⟩ := counterexample n hn
  refine (hN n (le_max_left N 4) Y ?_).elim hAlt hSym
  refine ⟨r, hr, ?_⟩
  intro source target
  exact (partitionFiber_card_eq Y source target).trans (hcount _ _)

end D5.S3.Combinatorics.Permutation.FangXiaTransitiveSubsets
