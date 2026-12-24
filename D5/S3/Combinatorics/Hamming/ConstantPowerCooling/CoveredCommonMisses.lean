/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Removing a covering block bounds common misses of an adjacent pair. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.PackingCommonMisses

/-! Common nonneighbors of a covered pair in a linear packing. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I : Type*} [Fintype V] [DecidableEq V]

theorem packedGraph_covered_misses_112 (hv : Fintype.card V = 112)
    (C : Finset I) (W : I → Finset V) (hk : ∀ i ∈ C, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ C → j ∈ C → i ≠ j → (W i ∩ W j).card ≤ 1)
    (x y : V) (hxy : (packedGraph C W).Adj x y)
    (U : Finset V)
    (hu : ∀ z ∈ U, ¬ (packedGraph C W).Adj x z ∧ ¬ (packedGraph C W).Adj y z)
    (a b : ℕ) (ha : (C.filter fun i => x ∈ W i).card + a = 10)
    (hb : (C.filter fun i => y ∈ W i).card + b = 10) :
    U.card ≤ 2 + a + b + a * b := by
  classical
  obtain ⟨i, hi, xi, yi'⟩ := (packedGraph_adj_iff C W x y).mp hxy
  have yi := Finset.mem_of_mem_erase yi'
  let D := C.erase i
  have sub : D ⊆ C := Finset.erase_subset _ _
  have lost (u v : V) (h : u ∈ W i) (k : v ∈ W i) : ¬ (packedGraph D W).Adj u v := by
    intro e
    obtain ⟨j, hj, uj, vj⟩ := (packedGraph_adj_iff D W u v).mp e
    have lim := hl (sub hj) hi (Finset.mem_erase.mp hj).1
    exact (not_lt_of_ge lim) (Finset.one_lt_card.mpr
      ⟨u, Finset.mem_inter.mpr ⟨uj, h⟩, v,
        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase vj, k⟩, e.ne⟩)
  have old (u v : V) (e : (packedGraph D W).Adj u v) : (packedGraph C W).Adj u v := by
    obtain ⟨j, hj, uj, vj⟩ := (packedGraph_adj_iff D W u v).mp e
    exact (packedGraph_adj_iff C W u v).mpr ⟨j, sub hj, uj, vj⟩
  have dis : Disjoint U (W i) := by
    apply Finset.disjoint_left.mpr
    intro z hz zi
    by_cases e : z = x
    · subst z
      exact (hu x hz).2 hxy.symm
    exact (hu z hz).1 ((packedGraph_adj_iff C W x z).mpr
      ⟨i, hi, xi, Finset.mem_erase.mpr ⟨e, zi⟩⟩)
  have dec (u : V) (h : u ∈ W i) (d : ℕ)
      (n : (C.filter fun j => u ∈ W j).card + d = 10) :
      (D.filter fun j => u ∈ W j).card + (d + 1) = 10 := by
    have eq : (D.filter fun j => u ∈ W j) = (C.filter fun j => u ∈ W j).erase i := by
      ext j
      simp only [D, Finset.mem_erase, Finset.mem_filter]
      tauto
    have mem : i ∈ C.filter (fun j => u ∈ W j) := Finset.mem_filter.mpr ⟨hi, h⟩
    have pos := Finset.card_pos.mpr ⟨i, mem⟩
    rw [eq, Finset.card_erase_of_mem mem]
    omega
  have cap := packedGraph_common_misses_112 hv D W (fun j hj => hk j (sub hj))
    (fun _ _ h k e => hl (sub h) (sub k) e) x y hxy.ne (lost x y xi yi) (U ∪ W i)
    (by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact ⟨fun e => (hu z h).1 (old x z e), fun e => (hu z h).2 (old y z e)⟩
      exact ⟨lost x z xi h, lost y z yi h⟩)
    (a + 1) (b + 1) (dec x xi a ha) (dec y yi b hb)
  rw [Finset.card_union_of_disjoint dis, hk i hi] at cap
  nlinarith

end CPECCBridge
