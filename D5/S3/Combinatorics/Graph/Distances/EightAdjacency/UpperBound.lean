/- GID: D5/S3/Combinatorics/Graph/Distances/EightAdjacency/UpperBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/EightAdjacency/UpperBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Triple charging bounds eight-adjacency generator repair. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

/-! # Triple charging for eight-adjacency generator repair -/

@[expose] public section

set_option autoImplicit false

open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Distances.EightAdjacency

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Open-neighborhood differences, together with either endpoint in the test set,
give all adjacency distinguishers. -/
theorem distinguishers_eq_outside_diff_union_endpoints {S : Finset V} {x y : V} (hxy : x ≠ y) :
    distinguishers H S x y = (outside H S x ∆ outside H S y) ∪ (S ∩ {x, y}) := by
  ext z
  rw [mem_distinguishers_iff H hxy]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_symmDiff,
    SimpleGraph.mem_neighborSet, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_symmDiff, outside, Finset.mem_filter]
  have hsx : H.Adj x z ↔ H.Adj z x := ⟨H.adj_symm, H.adj_symm⟩
  have hsy : H.Adj y z ↔ H.Adj z y := ⟨H.adj_symm, H.adj_symm⟩
  by_cases hz : z ∈ S <;> by_cases hx : H.Adj z x <;> by_cases hy : H.Adj z y <;>
    simp [hz, hsx, hsy, hx, hy, or_comm]

private theorem deficiency_intersection {S : Finset V} (hS : Generator H 8 S)
    {x y : V} (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    8 + 2 * (outside H S x ∩ outside H S y).card ≤
      (outside H S x).card + (outside H S y).card := by
  have hend : S ∩ {x, y} = ∅ := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false]
    rintro ⟨hz, rfl | rfl⟩
    · exact hx hz
    · exact hy hz
  have h := hS x y hxy
  rw [distinguishers_eq_outside_diff_union_endpoints H hxy, hend, Finset.union_empty,
    Finset.symmDiff_def] at h
  let A := outside H S x
  let B := outside H S y
  change 8 ≤ ((A \ B) ∪ (B \ A)).card at h
  have hu := Finset.card_union_le (A \ B) (B \ A)
  have ha := Finset.card_sdiff_add_card_inter A B
  have hb := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hb
  change 8 + 2 * (A ∩ B).card ≤ A.card + B.card
  omega

private theorem six_deficiency_count {S B : Finset V} (hS : Generator H 8 S)
    (hB : ∀ x ∈ B, x ∉ S ∧ (outside H S x).card = 6) :
    20 * B.card ≤ S.card.choose 3 := by
  let triples (x : V) := (outside H S x).powersetCard 3
  have hi : (B.sigma triples).card ≤ (S.powersetCard 3).card := by
    apply Finset.card_le_card_of_injOn (fun p : Σ _ : V, Finset V => p.2)
    · intro p hp
      have h := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2
      exact Finset.mem_powersetCard.mpr ⟨h.1.trans (Finset.filter_subset _ _), h.2⟩
    · rintro ⟨x, t⟩ hx ⟨y, u⟩ hy e
      change t = u at e
      subst u
      obtain ⟨hx, hxt⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hy, hyt⟩ := Finset.mem_sigma.mp hy
      have hxt := Finset.mem_powersetCard.mp hxt
      have hyt := Finset.mem_powersetCard.mp hyt
      have h := Finset.card_le_card (Finset.subset_inter hxt.1 hyt.1)
      have ht3 : t.card = 3 := hxt.2
      change t.card ≤ (outside H S x ∩ outside H S y).card at h
      obtain ⟨hxS, hx6⟩ := hB x hx
      obtain ⟨hyS, hy6⟩ := hB y hy
      have e : x = y := by
        by_contra hne
        have := deficiency_intersection H hS hxS hyS hne
        omega
      subst y
      rfl
  rw [Finset.card_sigma, Finset.sum_const_nat (fun x hx => by
    change ((outside H S x).powersetCard 3).card = 20
    rw [Finset.card_powersetCard, (hB x hx).2]
    decide), Finset.card_powersetCard, Nat.mul_comm] at hi
  exact hi

private theorem small_deficiency_count {S C : Finset V} (hS : Generator H 8 S)
    (hC : ∀ x ∈ C, x ∉ S ∧ (outside H S x).card ≤ 5) :
    C.card ≤ S.card.choose 2 + 1 := by
  classical
  let A (x : V) := outside H S x
  let P := C.filter fun x => 2 ≤ (A x).card
  have hp (x : ↥P) : ∃ t ⊆ A x, (t : Finset V).card = 2 :=
    Finset.exists_subset_card_eq (Finset.mem_filter.mp x.property).2
  choose t ht hcard using hp
  have hP : P.card ≤ S.card.choose 2 := by
    rw [← Finset.card_powersetCard, ← Finset.card_attach (s := P)]
    apply Finset.card_le_card_of_injOn t
    · intro x _
      exact Finset.mem_powersetCard.mpr ⟨(ht x).trans (Finset.filter_subset _ _), hcard x⟩
    · intro x _ y _ e
      by_contra hne
      obtain ⟨hxS, hx5⟩ := hC x (Finset.mem_filter.mp x.property).1
      obtain ⟨hyS, hy5⟩ := hC y (Finset.mem_filter.mp y.property).1
      have hi := Finset.card_le_card (Finset.subset_inter (ht x) (e ▸ ht y : t x ⊆ A y))
      have hpair := deficiency_intersection H hS hxS hyS (fun h => hne (Subtype.ext h))
      have hc := hcard x
      change 8 + 2 * (A x ∩ A y).card ≤ (A x).card + (A y).card at hpair
      change (A x).card ≤ 5 at hx5
      change (A y).card ≤ 5 at hy5
      omega
  have hsmall : (C \ P).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxC, hxP⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyC, hyP⟩ := Finset.mem_sdiff.mp hy
    have hx1 : ¬ 2 ≤ (A x).card := fun h => hxP (Finset.mem_filter.mpr ⟨hxC, h⟩)
    have hy1 : ¬ 2 ≤ (A y).card := fun h => hyP (Finset.mem_filter.mpr ⟨hyC, h⟩)
    by_contra hne
    have h := deficiency_intersection H hS (hC x hxC).1 (hC y hyC).1 hne
    change 8 + 2 * (A x ∩ A y).card ≤ (A x).card + (A y).card at h
    omega
  have hsplit := Finset.card_sdiff_add_card_inter C P
  rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at hsplit
  change (C \ P).card + P.card = C.card at hsplit
  omega

/-- Simultaneous finite witnesses for the two minima, with the cubic repair bound. -/
theorem adim_join_eight_size [Finite V] (h : ∃ T, Generator (joinOne H) 8 T) :
    ∃ s u : ℕ, adim H 8 = s ∧ adim (joinOne H) 8 = u ∧
      u ≤ s + (1 + s.choose 3 / 20 + 7 * (s + s.choose 2 + 1)) := by
  classical
  let _ := Fintype.ofFinite V
  have feasible : Generator H 8 (Finset.univ : Finset V) ∧
      ∀ x, 8 ≤ (outside H Finset.univ x).card + 1 := by
    obtain ⟨T, hT⟩ := h
    apply (generator_join_iff H).mp
    rw [← univ_option]
    exact generator_mono _ (Finset.subset_univ T) hT
  obtain ⟨S, hS, hs⟩ := exists_basis H ⟨Finset.univ, feasible.1⟩
  obtain ⟨U, _, hu⟩ := exists_basis (joinOne H) h
  let A := outside H S
  let B : Finset V := Finset.univ.filter fun x => x ∉ S ∧ (A x).card = 6
  let C : Finset V := Finset.univ.filter fun x => x ∉ S ∧ (A x).card ≤ 5
  let D := (S.filter fun x => (A x).card ≤ 6) ∪ C
  have hB (x : V) : x ∈ B ↔ x ∉ S ∧ (A x).card = 6 := by simp [B]
  have hC (x : V) : x ∈ C ↔ x ∉ S ∧ (A x).card ≤ 5 := by simp [C]
  have hBcard := six_deficiency_count H hS (fun x hx => (hB x).mp hx)
  have hCcard := small_deficiency_count H hS (fun x hx => (hC x).mp hx)
  have hDcard : D.card ≤ S.card + S.card.choose 2 + 1 :=
    (Finset.card_union_le _ _).trans (by
      have := Finset.card_filter_le S (fun x => (A x).card ≤ 6)
      omega)
  have hw (x : V) : ∃ W ⊆ outside H Finset.univ x, (W : Finset V).card = 7 :=
    Finset.exists_subset_card_eq (by have := feasible.2 x; omega)
  choose W hWsub hWcard using hw
  let R := D.biUnion W
  have hRcard : R.card ≤ 7 * (S.card + S.card.choose 2 + 1) := by
    have hr : R.card ≤ ∑ x ∈ D, (W x).card := Finset.card_biUnion_le
    rw [Finset.sum_const_nat fun x _ => hWcard x] at hr
    omega
  let Q := (S ∪ B) ∪ R
  have hSQ : S ⊆ Q := Finset.subset_union_left.trans Finset.subset_union_left
  have hgen : Generator (joinOne H) 8 Q.insertNone := by
    refine (generator_join_iff H).mpr ⟨generator_mono H hSQ hS, fun x => ?_⟩
    have hmono : A x ⊆ outside H Q x := Finset.filter_subset_filter _ hSQ
    by_cases hxB : x ∈ B
    · obtain ⟨hxS, hx6⟩ := (hB x).mp hxB
      have hxQ : x ∈ Q := Finset.mem_union_left R (Finset.mem_union_right S hxB)
      have hxout : x ∈ outside H Q x := Finset.mem_filter.mpr ⟨hxQ, H.irrefl⟩
      have hnot : x ∉ A x := fun h => hxS (Finset.mem_filter.mp h).1
      have hc := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hxout, hmono⟩)
      rw [Finset.card_insert_of_notMem hnot, hx6] at hc
      omega
    · by_cases hxD : x ∈ D
      · have hsub : W x ⊆ outside H Q x := by
          intro z hz
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_right (S ∪ B) (Finset.mem_biUnion.mpr ⟨x, hxD, hz⟩),
              (Finset.mem_filter.mp (hWsub x hz)).2⟩
        have hc := Finset.card_le_card hsub
        rw [hWcard] at hc
        omega
      · have hc := Finset.card_le_card hmono
        by_contra! hbad
        have hx6 : (A x).card ≤ 6 := by omega
        by_cases hxS : x ∈ S
        · exact hxD (Finset.mem_union_left C (Finset.mem_filter.mpr ⟨hxS, hx6⟩))
        · by_cases he : (A x).card = 6
          · exact hxB ((hB x).mpr ⟨hxS, he⟩)
          · exact hxD (Finset.mem_union_right _ ((hC x).mpr ⟨hxS, by omega⟩))
  have hcQ : Q.card ≤ S.card + B.card + R.card :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hbdiv : B.card ≤ S.card.choose 3 / 20 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using hBcard)
  have hmin := adim_le_card (joinOne H) hgen
  rw [hu, ENat.natCast_le_natCast, Finset.card_insertNone] at hmin
  exact ⟨S.card, U.card, hs, hu, by omega⟩

end D5.S3.Combinatorics.Graph.Distances.EightAdjacency
