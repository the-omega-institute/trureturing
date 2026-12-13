/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Common nonneighbors of an uncovered pair in a uniform linear packing. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking
import Mathlib.Tactic.Linarith

/-! Each pair of incident blocks contributes at most one common neighbor. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I : Type*} [Fintype V] [DecidableEq V]

theorem packedGraph_common_misses (C : Finset I) (W : I → Finset V) (k : ℕ)
    (hk : ∀ i ∈ C, (W i).card = k)
    (hl : ∀ ⦃i j : I⦄, i ∈ C → j ∈ C → i ≠ j → (W i ∩ W j).card ≤ 1)
    (x y : V) (hne : x ≠ y) (hxy : ¬ (packedGraph C W).Adj x y)
    (U : Finset V)
    (hu : ∀ z ∈ U, ¬ (packedGraph C W).Adj x z ∧ ¬ (packedGraph C W).Adj y z) :
    U.card + (k - 1) * ((C.filter fun i => x ∈ W i).card +
      (C.filter fun i => y ∈ W i).card) ≤ Fintype.card V +
      (C.filter fun i => x ∈ W i).card * (C.filter fun i => y ∈ W i).card := by
  classical
  let A := C.filter fun i => x ∈ W i
  let B := C.filter fun i => y ∈ W i
  let X := (packedGraph C W).neighborFinset x
  let Y := (packedGraph C W).neighborFinset y
  let f := fun ij : I × I => W ij.1 ∩ W ij.2
  have hsub : X ∩ Y ⊆ (A ×ˢ B).biUnion f := by
    intro z hz
    obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hz
    obtain ⟨i, hi, hxi, hzi⟩ := (packedGraph_adj_iff C W x z).mp
      (by simpa only [X, SimpleGraph.mem_neighborFinset] using hx)
    obtain ⟨j, hj, hyj, hzj⟩ := (packedGraph_adj_iff C W y z).mp
      (by simpa only [Y, SimpleGraph.mem_neighborFinset] using hy)
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hi, hxi⟩, Finset.mem_filter.mpr ⟨hj, hyj⟩⟩,
      Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hzi, Finset.mem_of_mem_erase hzj⟩⟩
  have hcap : (X ∩ Y).card ≤ A.card * B.card := by
    calc
      _ ≤ ((A ×ˢ B).biUnion f).card := Finset.card_le_card hsub
      _ ≤ ∑ ij ∈ A ×ˢ B, (f ij).card := Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ A ×ˢ B, 1 := by
        apply Finset.sum_le_sum
        rintro ⟨i, j⟩ hij
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
        obtain ⟨hci, hxi⟩ := Finset.mem_filter.mp hi
        obtain ⟨hcj, hyj⟩ := Finset.mem_filter.mp hj
        apply hl hci hcj
        intro he
        change i = j at he
        subst j
        exact hxy ((packedGraph_adj_iff C W x y).mpr
          ⟨i, hci, hxi, Finset.mem_erase.mpr ⟨hne.symm, hyj⟩⟩)
      _ = _ := by simp
  have hd : Disjoint U (X ∪ Y) := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    exact (Finset.mem_union.mp h).elim
      (fun hx => (hu z hz).1 (by simpa only [X, SimpleGraph.mem_neighborFinset] using hx))
      (fun hy => (hu z hz).2 (by simpa only [Y, SimpleGraph.mem_neighborFinset] using hy))
  have hc := Finset.card_le_univ (U ∪ (X ∪ Y))
  rw [Finset.card_union_of_disjoint hd] at hc
  have he := Finset.card_union_add_card_inter X Y
  have hx : X.card = (k - 1) * A.card :=
    (SimpleGraph.card_neighborFinset_eq_degree _ _).trans (packedGraph_degree C W k hk hl x)
  have hy : Y.card = (k - 1) * B.card :=
    (SimpleGraph.card_neighborFinset_eq_degree _ _).trans (packedGraph_degree C W k hk hl y)
  change U.card + (k - 1) * (A.card + B.card) ≤ Fintype.card V + A.card * B.card
  rw [Nat.mul_add, ← hx, ← hy]
  omega

theorem packedGraph_common_misses_112 (hv : Fintype.card V = 112)
    (C : Finset I) (W : I → Finset V) (hk : ∀ i ∈ C, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ C → j ∈ C → i ≠ j → (W i ∩ W j).card ≤ 1)
    (x y : V) (hne : x ≠ y) (hxy : ¬ (packedGraph C W).Adj x y)
    (U : Finset V)
    (hu : ∀ z ∈ U, ¬ (packedGraph C W).Adj x z ∧ ¬ (packedGraph C W).Adj y z)
    (a b : ℕ) (ha : (C.filter fun i => x ∈ W i).card + a = 10)
    (hb : (C.filter fun i => y ∈ W i).card + b = 10) : U.card ≤ 12 + a * b := by
  have h := packedGraph_common_misses C W 11 hk hl x y hne hxy U hu
  rw [hv, show 11 - 1 = (10 : ℕ) by decide] at h
  nlinarith [congrArg (fun z : ℕ => z * b) ha,
    congrArg (fun z : ℕ => (C.filter fun i => x ∈ W i).card * z) hb]

end CPECCBridge
