/- GID: D5/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/SixAdjacency/UpperBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pair-counting repair for six-adjacency generators. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff

/-! # Pair-counting repair for six-adjacency generators -/

@[expose] public section

set_option autoImplicit false

open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Distances.SixAdjacency

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

private theorem distinguishers_eq_symmDiff_outside {S : Finset V} {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    distinguishers H S x y = outside H S x ∆ outside H S y := by
  ext z
  rw [mem_distinguishers_iff H hxy, Finset.mem_symmDiff]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_symmDiff,
    SimpleGraph.mem_neighborSet, outside, Finset.mem_filter]
  by_cases hz : z ∈ S
  · have hzx : z ≠ x := by rintro rfl; exact hx hz
    have hzy : z ≠ y := by rintro rfl; exact hy hz
    have hadjx : H.Adj x z ↔ H.Adj z x := ⟨H.adj_symm, H.adj_symm⟩
    have hadjy : H.Adj y z ↔ H.Adj z y := ⟨H.adj_symm, H.adj_symm⟩
    by_cases hax : H.Adj z x <;> by_cases hay : H.Adj z y <;>
      simp [hz, hzx, hzy, hadjx, hadjy, hax, hay]
  · simp [hz]

private theorem card_symmDiff_add_twice_inter (A B : Finset V) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hdisjoint : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp hz').1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisjoint]
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  omega

private theorem outside_pair_bound {S : Finset V} (hS : Generator H 6 S) {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    6 + 2 * (outside H S x ∩ outside H S y).card ≤
      (outside H S x).card + (outside H S y).card := by
  have hd := hS x y hxy
  rw [distinguishers_eq_symmDiff_outside H hx hy hxy] at hd
  have hc := card_symmDiff_add_twice_inter (outside H S x) (outside H S y)
  omega

private theorem four_outside_packing {S B : Finset V} (hS : Generator H 6 S)
    (hB : ∀ x ∈ B, x ∉ S ∧ (outside H S x).card = 4) :
    6 * B.card ≤ S.card.choose 2 := by
  let pairs (x : V) := (outside H S x).powersetCard 2
  have hinj : (B.sigma pairs).card ≤ (S.powersetCard 2).card := by
    apply Finset.card_le_card_of_injOn (fun p : Σ _ : V, Finset V => p.2)
    · intro p hp
      obtain ⟨_, hpPair⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpPair
      exact Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.filter_subset _ _), hcard⟩
    · rintro ⟨x, p⟩ hp ⟨y, q⟩ hq hpq
      change p = q at hpq
      subst q
      obtain ⟨hx, hxp⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hy, hyp⟩ := Finset.mem_sigma.mp hq
      obtain ⟨hxS, hx4⟩ := hB x hx
      obtain ⟨hyS, hy4⟩ := hB y hy
      have hsub : p ⊆ outside H S x ∩ outside H S y :=
        Finset.subset_inter (Finset.mem_powersetCard.mp hxp).1
          (Finset.mem_powersetCard.mp hyp).1
      have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hxp).2
      have hcard := Finset.card_le_card hsub
      have hxy : x = y := by
        by_contra hne
        have hbound := outside_pair_bound H hS hxS hyS hne
        omega
      subst y
      rfl
  have hcard (x : V) (hx : x ∈ B) : (pairs x).card = 6 := by
    change ((outside H S x).powersetCard 2).card = 6
    rw [Finset.card_powersetCard, (hB x hx).2]
    decide
  rw [Finset.card_sigma, Finset.sum_const_nat hcard, Finset.card_powersetCard,
    Nat.mul_comm] at hinj
  exact hinj

private theorem small_outside_count {S C : Finset V} (hS : Generator H 6 S)
    (hC : ∀ x ∈ C, x ∉ S ∧ (outside H S x).card ≤ 3) :
    C.card ≤ 1 + S.card := by
  by_cases hone : 1 < C.card
  · have hpair {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
        (outside H S x).card = 3 ∧ Disjoint (outside H S x) (outside H S y) := by
      obtain ⟨hxS, hx3⟩ := hC x hx
      obtain ⟨hyS, hy3⟩ := hC y hy
      have hbound := outside_pair_bound H hS hxS hyS hxy
      refine ⟨by omega, ?_⟩
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      omega
    have htriples (x : V) (hx : x ∈ C) : (outside H S x).card = 3 := by
      have hpos : 0 < (C.erase x).card := by
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      obtain ⟨hyx, hyC⟩ := Finset.mem_erase.mp hy
      exact (hpair hx hyC hyx.symm).1
    have hdisjoint : (C : Set V).PairwiseDisjoint (outside H S) :=
      fun _ hx _ hy hxy => (hpair hx hy hxy).2
    have hsubset : C.biUnion (outside H S) ⊆ S := by
      intro z hz
      obtain ⟨x, _, hzx⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hzx).1
    have hcard := Finset.card_le_card hsubset
    rw [Finset.card_biUnion hdisjoint, Finset.sum_const_nat htriples] at hcard
    omega
  · omega

private theorem generator_mono {k : ℕ} {S T : Finset V} (hST : S ⊆ T)
    (hS : Generator H k S) : Generator H k T := by
  intro x y hxy
  exact (hS x y hxy).trans (Finset.card_le_card (Finset.filter_subset_filter _ hST))

private theorem feasible_full [Fintype V] {k : ℕ}
    (h : ∃ T, Generator (joinOne H) k T) :
    Generator H k (Finset.univ : Finset V) ∧
      ∀ x, k ≤ (outside H Finset.univ x).card + 1 := by
  obtain ⟨T, hT⟩ := h
  have hsub : T ⊆ (Finset.univ : Finset V).insertNone := by
    intro z _
    cases z <;> simp
  exact (generator_join_iff H).mp (generator_mono (joinOne H) hsub hT)

/-- Extend any six-generator and include the apex when the join admits a six-generator. -/
theorem repair_six_extension [Finite V] {S : Finset V} (hS : Generator H 6 S)
    (h : ∃ T, Generator (joinOne H) 6 T) :
    ∃ T : Finset (Option V), S.insertNone ⊆ T ∧ Generator (joinOne H) 6 T ∧
      T.card ≤ S.card + (1 + S.card.choose 2 / 6 + 5 * (1 + 2 * S.card)) := by
  classical
  let _ := Fintype.ofFinite V
  let B : Finset V := Finset.univ.filter fun x => x ∉ S ∧ (outside H S x).card = 4
  let C : Finset V := Finset.univ.filter fun x => x ∉ S ∧ (outside H S x).card ≤ 3
  let D : Finset V := (S.filter fun x => (outside H S x).card ≤ 4) ∪ C
  have hB (x : V) : x ∈ B ↔ x ∉ S ∧ (outside H S x).card = 4 := by simp [B]
  have hC (x : V) : x ∈ C ↔ x ∉ S ∧ (outside H S x).card ≤ 3 := by simp [C]
  have hBcard := four_outside_packing H hS (fun x hx => (hB x).mp hx)
  have hCcard := small_outside_count H hS (fun x hx => (hC x).mp hx)
  have hDcard : D.card ≤ 1 + 2 * S.card := by
    have hu := Finset.card_union_le (S.filter fun x => (outside H S x).card ≤ 4) C
    have hf := Finset.card_filter_le S (fun x => (outside H S x).card ≤ 4)
    change D.card ≤ _ at hu
    omega
  have hwitness (x : V) : ∃ W ⊆ outside H Finset.univ x, (W : Finset V).card = 5 := by
    have hx := (feasible_full H h).2 x
    exact Finset.exists_subset_card_eq (by omega)
  choose W hWsub hWcard using hwitness
  let R := D.biUnion W
  have hRcard : R.card ≤ 5 * (1 + 2 * S.card) := by
    have hu : R.card ≤ ∑ x ∈ D, (W x).card := Finset.card_biUnion_le
    rw [Finset.sum_const_nat fun x _ => hWcard x] at hu
    omega
  let U := (S ∪ B) ∪ R
  have hSU : S ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨U.insertNone, ?_, (generator_join_iff H).mpr
    ⟨generator_mono H hSU hS, ?_⟩, ?_⟩
  · intro z hz
    cases z with
    | none => simp
    | some z => exact Finset.some_mem_insertNone.mpr (hSU (Finset.some_mem_insertNone.mp hz))
  · intro x
    have hmono : outside H S x ⊆ outside H U x := Finset.filter_subset_filter _ hSU
    by_cases hxB : x ∈ B
    · obtain ⟨hxS, hx4⟩ := (hB x).mp hxB
      have hxU : x ∈ U := Finset.mem_union_left R (Finset.mem_union_right S hxB)
      have hxout : x ∈ outside H U x := Finset.mem_filter.mpr ⟨hxU, H.irrefl⟩
      have hxnot : x ∉ outside H S x := fun hx => hxS (Finset.mem_filter.mp hx).1
      have hins := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hxout, hmono⟩)
      rw [Finset.card_insert_of_notMem hxnot, hx4] at hins
      omega
    · by_cases hxD : x ∈ D
      · have hsub : W x ⊆ outside H U x := by
          intro z hz
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_right (S ∪ B) (Finset.mem_biUnion.mpr ⟨x, hxD, hz⟩),
              (Finset.mem_filter.mp (hWsub x hz)).2⟩
        have hcard := Finset.card_le_card hsub
        rw [hWcard] at hcard
        omega
      · have hcard := Finset.card_le_card hmono
        by_contra! hbad
        have hx4 : (outside H S x).card ≤ 4 := by omega
        by_cases hxS : x ∈ S
        · exact hxD (Finset.mem_union_left C (Finset.mem_filter.mpr ⟨hxS, hx4⟩))
        · by_cases heq : (outside H S x).card = 4
          · exact hxB ((hB x).mpr ⟨hxS, heq⟩)
          · exact hxD (Finset.mem_union_right _ ((hC x).mpr ⟨hxS, by omega⟩))
  · have hUcard : U.card ≤ S.card + B.card + R.card :=
      (Finset.card_union_le (S ∪ B) R).trans
        (Nat.add_le_add_right (Finset.card_union_le S B) R.card)
    have hBdiv : B.card ≤ S.card.choose 2 / 6 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using hBcard)
    rw [Finset.card_insertNone]
    omega

/-- Cardinalities realizing both minima and satisfying the six-generator bound. -/
theorem adim_join_six_size [Finite V] (h : ∃ T, Generator (joinOne H) 6 T) :
    ∃ s u : ℕ, adim H 6 = s ∧ adim (joinOne H) 6 = u ∧
      u ≤ s + (1 + s.choose 2 / 6 + 5 * (1 + 2 * s)) := by
  let _ := Fintype.ofFinite V
  obtain ⟨S, hS, hs⟩ := exists_basis H ⟨Finset.univ, (feasible_full H h).1⟩
  obtain ⟨U, _, hu⟩ := exists_basis (joinOne H) h
  obtain ⟨T, _, hT, hcard⟩ := repair_six_extension H hS h
  have hle := adim_le_card (joinOne H) hT
  rw [hu] at hle
  exact ⟨S.card, U.card, hs, hu, (by exact_mod_cast hle : U.card ≤ T.card).trans hcard⟩

end D5.S3.Combinatorics.Graph.Distances.SixAdjacency
