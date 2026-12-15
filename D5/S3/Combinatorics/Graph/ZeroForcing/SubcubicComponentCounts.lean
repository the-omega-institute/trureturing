/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts
   mirror-E: none(waiver:finite-counting)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite]
   utility: none
   digest: The contributions from complement components are affine in the number of outside vertices. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicLogConcavity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Internal white sets and their extensions outside a complement component -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts

open Finset SubcubicLogConcavity
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree (Black IsZeroForcing)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex set of a complement component. -/
noncomputable def vertices (H : SimpleGraph V) (C : H.ConnectedComponent) : Finset V :=
  inComponent H C univ

omit [DecidableEq V] in
theorem mem_vertices (H : SimpleGraph V) (C : H.ConnectedComponent) (v : V) :
    v ∈ vertices H C ↔ H.connectedComponentMk v = C := by
  classical
  simp [vertices, inComponent]

/-- Successful white sets contained entirely in the component. -/
noncomputable def internal (H : SimpleGraph V) (C : H.ConnectedComponent) (k : ℕ) :
    Finset (Finset V) := by
  classical
  exact (whiteSets Hᶜ k).filter (· ⊆ vertices H C)

/-- Successful internal sets admitting a common neighbor in the complement. -/
noncomputable def extendible (H : SimpleGraph V) [DecidableRel H.Adj]
    (C : H.ConnectedComponent) (k : ℕ) : Finset (Finset V) := by
  classical
  exact (internal H C k).filter fun S => ∃ u, S ⊆ H.neighborFinset u

omit [DecidableEq V] in
private theorem center_in_vertices {H : SimpleGraph V} [DecidableRel H.Adj]
    {C : H.ConnectedComponent} {S : Finset V} {u : V}
    (hne : S.Nonempty) (hS : S ⊆ vertices H C) (hu : S ⊆ H.neighborFinset u) :
    u ∈ vertices H C := by
  obtain ⟨v, hv⟩ := hne
  have hadj := (SimpleGraph.mem_neighborFinset H u v).mp (hu hv)
  exact (mem_vertices H C u).mpr ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans
    ((mem_vertices H C v).mp (hS hv)))

omit [DecidableEq V] in
private theorem outside_adj {H : SimpleGraph V} {C : H.ConnectedComponent} {u w : V}
    (hu : u ∈ vertices H C) (hw : w ∉ vertices H C) : Hᶜ.Adj u w := by
  refine (SimpleGraph.compl_adj H u w).mpr ⟨fun h => hw (h ▸ hu), fun ha => hw ?_⟩
  exact (mem_vertices H C w).mpr
    ((SimpleGraph.ConnectedComponent.eq.mpr ha.symm.reachable).trans ((mem_vertices H C u).mp hu))

private theorem restrict_eq (H : SimpleGraph V) (C : H.ConnectedComponent)
    (W : Finset V) : inComponent H C W = W ∩ vertices H C := by
  classical
  ext v
  simp [inComponent, mem_vertices]

private theorem restrict_insert {H : SimpleGraph V} {C : H.ConnectedComponent}
    {S : Finset V} {w : V} (hS : S ⊆ vertices H C) (hw : w ∉ vertices H C) :
    inComponent H C (insert w S) = S := by
  rw [restrict_eq]
  ext v
  simp only [mem_inter, mem_insert]
  exact ⟨fun ⟨h, hv⟩ => h.resolve_left (fun h' => hw (h' ▸ hv)), fun h => ⟨Or.inr h, hS h⟩⟩

private theorem restrict_first_residue {H : SimpleGraph V} [DecidableRel H.Adj]
    {C : H.ConnectedComponent} {S : Finset V} {u w : V} {k : ℕ}
    (hk : 2 ≤ k) (hu : S ⊆ H.neighborFinset u)
    (hC : k ≤ (inComponent H C (insert w S)).card) :
    S ⊆ vertices H C := by
  classical
  by_cases heq : H.connectedComponentMk u = C
  · intro v hv
    have hadj := (SimpleGraph.mem_neighborFinset H u v).mp (hu hv)
    exact (mem_vertices H C v).mpr
      ((SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans heq)
  · have hsub : inComponent H C (insert w S) ⊆ {w} := by
      intro v hv
      rw [restrict_eq] at hv
      rcases mem_insert.mp (mem_inter.mp hv).1 with rfl | hvS
      · exact mem_singleton_self _
      · have hadj := (SimpleGraph.mem_neighborFinset H u v).mp (hu hvS)
        exact (heq ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans
          ((mem_vertices H C v).mp (mem_inter.mp hv).2))).elim
    have h := hC.trans (card_le_card hsub)
    simp at h
    omega

/-- At any rank at least three, the component count is the internal count plus the number
of extendible residues multiplied by the number of vertices outside the component. -/
theorem component_count_succ (H : SimpleGraph V) [DecidableRel H.Adj]
    (C : H.ConnectedComponent) {k : ℕ} (hk : 2 ≤ k) :
    componentCount H (k + 1) C = (internal H C (k + 1)).card +
      (Fintype.card V - (vertices H C).card) * (extendible H C k).card := by
  classical
  let A := vertices H C
  let pairs := extendible H C k ×ˢ Aᶜ
  let addTarget : Finset V × V → Finset V := fun p => insert p.2 p.1
  have hinj : (pairs : Set (Finset V × V)).InjOn addTarget := by
    rintro ⟨S, w⟩ hp ⟨T, z⟩ hq he
    have hp' := mem_product.mp (show (S, w) ∈ pairs from hp)
    have hq' := mem_product.mp (show (T, z) ∈ pairs from hq)
    have hS := (mem_filter.mp (mem_filter.mp hp'.1).1).2
    have hT := (mem_filter.mp (mem_filter.mp hq'.1).1).2
    have hw := mem_compl.mp hp'.2
    have hz := mem_compl.mp hq'.2
    change insert w S = insert z T at he
    have hST : S = T := calc
      S = inComponent H C (insert w S) := (restrict_insert hS hw).symm
      _ = inComponent H C (insert z T) := congrArg (inComponent H C) he
      _ = T := restrict_insert hT hz
    subst T
    have hm : w ∈ insert z S := he ▸ mem_insert_self w S
    exact Prod.ext rfl ((mem_insert.mp hm).resolve_right (fun h => hw (hS h)))
  have hd : Disjoint (internal H C (k + 1)) (pairs.image addTarget) := by
    rw [Finset.disjoint_left]
    intro W hi ho
    obtain ⟨⟨S, w⟩, hp, rfl⟩ := mem_image.mp ho
    exact (mem_compl.mp (mem_product.mp hp).2)
      ((mem_filter.mp hi).2 (mem_insert_self w S))
  have hsplit : componentFamily H (k + 1) C =
      internal H C (k + 1) ∪ pairs.image addTarget := by
    ext W
    rw [mem_union]
    constructor
    · intro hW
      obtain ⟨hForce, hC⟩ := mem_filter.mp hW
      by_cases hWA : W ⊆ A
      · exact Or.inl (mem_filter.mpr ⟨hForce, hWA⟩)
      · obtain ⟨S, hS, u, w, hu, _, rfl⟩ := (white_step H).mp hForce
        have hSsub := restrict_first_residue hk hu
          (show k ≤ (inComponent H C (insert w S)).card by simpa using hC)
        have hw : w ∉ A := fun h => hWA (insert_subset_iff.mpr ⟨h, hSsub⟩)
        exact Or.inr (mem_image.mpr ⟨(S, w), mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hS, hSsub⟩, u, hu⟩, mem_compl.mpr hw⟩, rfl⟩)
    · rintro (hi | ho)
      · obtain ⟨hW, hsub⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨hW, ?_⟩
        rw [restrict_eq, inter_eq_left.mpr hsub, (mem_whiteSets.mp hW).1]
        omega
      · obtain ⟨⟨S, w⟩, hp, rfl⟩ := mem_image.mp ho
        obtain ⟨hS, hw⟩ := mem_product.mp hp
        obtain ⟨hS, u, hu⟩ := mem_filter.mp hS
        obtain ⟨hS, hSsub⟩ := mem_filter.mp hS
        have hcard := (mem_whiteSets.mp hS).1
        have hw' := mem_compl.mp hw
        have hcenter := center_in_vertices (card_pos.mp (by omega)) hSsub hu
        refine mem_filter.mpr ⟨(white_step H).mpr
          ⟨S, hS, u, w, hu, outside_adj hcenter hw', rfl⟩, ?_⟩
        change k + 1 - 1 ≤ (inComponent H C (insert w S)).card
        rw [restrict_insert hSsub hw', hcard]
        omega
  rw [componentCount, hsplit, card_union_of_disjoint hd, card_image_of_injOn hinj,
    card_product, card_compl, Nat.mul_comm (extendible H C k).card]

/-- In a subcubic complement an extendible successful triple is the full neighborhood of
one of its common neighbors. -/
theorem mem_productive (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (C : H.ConnectedComponent) (S : Finset V) :
    S ∈ extendible H C 3 ↔ S ∈ internal H C 3 ∧ ∃ u, H.neighborFinset u = S := by
  classical
  constructor
  · intro h
    obtain ⟨hi, u, hu⟩ := mem_filter.mp h
    have hc := (mem_whiteSets.mp (mem_filter.mp hi).1).1
    exact ⟨hi, u, (eq_of_subset_of_card_le hu ((hH u).trans_eq hc.symm)).symm⟩
  · rintro ⟨hi, u, rfl⟩
    exact mem_filter.mpr ⟨hi, u, Subset.rfl⟩

#print axioms component_count_succ
#print axioms mem_productive

private theorem singleton_succeeds (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (hn : 5 ≤ Fintype.card V) (v : V) :
    ({v} : Finset V) ∈ whiteSets Hᶜ 1 := by
  classical
  let excluded := insert v (H.neighborFinset v)
  have hcard : excluded.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ (hH v))
  have hnonempty : excludedᶜ.Nonempty := by
    apply card_pos.mp
    rw [card_compl]
    omega
  obtain ⟨u, hu⟩ := hnonempty
  have hu' := mem_compl.mp hu
  have hAdj : Hᶜ.Adj u v := by
    refine (SimpleGraph.compl_adj H u v).mpr ⟨?_, ?_⟩
    · exact fun h => hu' (mem_insert.mpr (Or.inl h))
    · exact fun h => hu' (mem_insert_of_mem ((SimpleGraph.mem_neighborFinset H v u).mpr h.symm))
  refine (white_step H (k := 0)).mpr ⟨∅, mem_whiteSets.mpr ⟨rfl, ?_⟩, u, v,
    empty_subset _, hAdj, rfl⟩
  exact fun a => .init (by simp)

/-- In a subcubic complement at ambient order at least five, each component vertex is a
successful singleton. This initializes the internal recursion even for small components. -/
theorem mem_internal_one (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (hn : 5 ≤ Fintype.card V)
    (C : H.ConnectedComponent) (S : Finset V) :
    S ∈ internal H C 1 ↔ ∃ v ∈ vertices H C, S = {v} := by
  classical
  constructor
  · intro h
    obtain ⟨hS, hsub⟩ := mem_filter.mp h
    obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_whiteSets.mp hS).1
    exact ⟨v, hsub (mem_singleton_self _), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact mem_filter.mpr ⟨singleton_succeeds H hH hn v, singleton_subset_iff.mpr hv⟩

/-- Once an internal residue is nonempty, every source for an internal extension
belongs to the same component. -/
theorem mem_internal_succ (H : SimpleGraph V) [DecidableRel H.Adj]
    (C : H.ConnectedComponent) {k : ℕ} (hk : 0 < k) (W : Finset V) :
    W ∈ internal H C (k + 1) ↔
      ∃ S ∈ internal H C k, ∃ u ∈ vertices H C, ∃ w ∈ vertices H C,
        S ⊆ H.neighborFinset u ∧ Hᶜ.Adj u w ∧ W = insert w S := by
  classical
  constructor
  · intro h
    obtain ⟨hf, hWA⟩ := mem_filter.mp h
    obtain ⟨S, hS, u, w, hSu, hadj, rfl⟩ := (white_step H).mp hf
    have hSA : S ⊆ vertices H C := (subset_insert _ _).trans hWA
    have hSnonempty : S.Nonempty := card_pos.mp (by rw [(mem_whiteSets.mp hS).1]; exact hk)
    exact ⟨S, mem_filter.mpr ⟨hS, hSA⟩, u, center_in_vertices hSnonempty hSA hSu,
      w, hWA (mem_insert_self _ _), hSu, hadj, rfl⟩
  · rintro ⟨S, hS, u, _, w, hw, hSu, hadj, rfl⟩
    obtain ⟨hf, hSA⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨(white_step H).mpr ⟨S, hf, u, w, hSu, hadj, rfl⟩,
      insert_subset_iff.mpr ⟨hw, hSA⟩⟩

/-- An internal pair at ambient order at least five is successful exactly when it has a
distinguishing source within the component. -/
theorem mem_internal_pair (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (hn : 5 ≤ Fintype.card V)
    (C : H.ConnectedComponent) (P : Finset V) :
    P ∈ internal H C 2 ↔ ∃ u ∈ vertices H C, ∃ x ∈ vertices H C, ∃ y ∈ vertices H C,
      H.Adj u x ∧ Hᶜ.Adj u y ∧ P = {y, x} := by
  constructor
  · intro h
    obtain ⟨S, hS, u, hu, w, hw, hSu, hadj, rfl⟩ :=
      (mem_internal_succ H C (k := 1) (by decide) P).mp h
    obtain ⟨x, hx, rfl⟩ := (mem_internal_one H hH hn C S).mp hS
    exact ⟨u, hu, x, hx, w, hw, (SimpleGraph.mem_neighborFinset _ _ _).mp
      (hSu (mem_singleton_self _)), hadj, rfl⟩
  · rintro ⟨u, hu, x, hx, y, hy, hux, huy, rfl⟩
    exact (mem_internal_succ H C (k := 1) (by decide) _).mpr
      ⟨{x}, (mem_internal_one H hH hn C _).mpr ⟨x, hx, rfl⟩, u, hu, y, hy,
        singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hux), huy, rfl⟩

#print axioms mem_internal_one
#print axioms mem_internal_succ
#print axioms mem_internal_pair
private theorem common_neighbors_le_two (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) {P : Finset V}
    (hP : P ∈ whiteSets Hᶜ 2) :
    (univ.filter fun u => P ⊆ H.neighborFinset u).card ≤ 2 := by
  classical
  obtain ⟨hcard, hforce⟩ := mem_whiteSets.mp hP
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
  let N := univ.filter fun u => ({x, y} : Finset V) ⊆ H.neighborFinset u
  have hsub (v : V) (hv : v ∈ ({x, y} : Finset V)) : N ⊆ H.neighborFinset v := by
    intro u hu
    exact (SimpleGraph.mem_neighborFinset H v u).mpr
      ((SimpleGraph.mem_neighborFinset H u v).mp ((mem_filter.mp hu).2 hv)).symm
  change N.card ≤ 2
  by_contra! hN
  have hx : N = H.neighborFinset x :=
    eq_of_subset_of_card_le (hsub x (mem_insert_self _ _)) ((hH x).trans hN)
  have hy : N = H.neighborFinset y :=
    eq_of_subset_of_card_le (hsub y (mem_insert_of_mem (mem_singleton_self _))) ((hH y).trans hN)
  have ht : Twins Hᶜ x y := by
    intro v hvx hvy
    have hAdj : H.Adj x v ↔ H.Adj y v := by
      rw [← SimpleGraph.mem_neighborFinset, ← SimpleGraph.mem_neighborFinset, ← hx, ← hy]
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, H.adj_comm v x, H.adj_comm v y]
    exact ⟨fun a => ⟨hvy, fun hy => a.2 (hAdj.mpr hy)⟩,
      fun a => ⟨hvx, fun hx => a.2 (hAdj.mp hx)⟩⟩
  have single {v : V} (hm : v ∈ ({x, y} : Finset V)) :
      IsZeroForcing Hᶜ (({v} : Finset V)ᶜ : Finset V) := by
    intro a
    apply Black.mono _ (hforce a)
    simpa only [coe_compl, Set.compl_subset_compl] using
      (show (↑({v} : Finset V) : Set V) ⊆ ↑({x, y} : Finset V) from
        coe_subset.mpr (singleton_subset_iff.mpr hm))
  exact (pair_forces_iff hxy (single (mem_insert_self _ _))
    (single (mem_insert_of_mem (mem_singleton_self _)))).mp hforce ht

/-- A successful triple in a subcubic complement has at most one common neighbor. -/
theorem productive_center_unique (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) {S : Finset V}
    (hS : S ∈ whiteSets Hᶜ 3) :
    Set.Subsingleton {u | S ⊆ H.neighborFinset u} := by
  classical
  intro u hu v hv
  change S ⊆ H.neighborFinset u at hu
  change S ⊆ H.neighborFinset v at hv
  by_contra huv
  obtain ⟨P, hP, w, z, hw, hf, rfl⟩ := (white_step H).mp hS
  have hzu : z ∈ H.neighborFinset u := hu (mem_insert_self _ _)
  have hzv : z ∈ H.neighborFinset v := hv (mem_insert_self _ _)
  have hdiff (a : V) (ha : z ∈ H.neighborFinset a) : w ≠ a := fun h =>
    ((SimpleGraph.compl_adj H w z).mp hf).2 ((SimpleGraph.mem_neighborFinset H w z).mp (h ▸ ha))
  have hsub : ({w, u, v} : Finset V) ⊆ univ.filter (fun a => P ⊆ H.neighborFinset a) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, hw⟩
    · exact mem_filter.mpr ⟨mem_univ _, fun b hb => hu (mem_insert_of_mem hb)⟩
    · exact mem_filter.mpr ⟨mem_univ _, fun b hb => hv (mem_insert_of_mem hb)⟩
  have hc := (card_le_card hsub).trans (common_neighbors_le_two H hH hP)
  simp [hdiff _ hzu, hdiff _ hzv, huv] at hc

/-- A component's quadruple count is at most the productive triple count times the number
of vertices outside a productive triple and its center. -/
theorem quadruples_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (C : H.ConnectedComponent) :
    componentCount H 4 C ≤ (Fintype.card V - 4) * (extendible H C 3).card := by
  classical
  let F := extendible H C 3
  let source (S : Finset V) : V := if hs : S ∈ F then Classical.choose (mem_filter.mp hs).2
    else C.out
  have hsource {S : Finset V} (hS : S ∈ F) : S ⊆ H.neighborFinset (source S) := by
    unfold source
    rw [dite_eq_left hS]
    exact Classical.choose_spec (mem_filter.mp hS).2
  let extensions (S : Finset V) := ((insert (source S) S)ᶜ).image fun w => insert w S
  have hcover : componentFamily H 4 C ⊆ F.biUnion extensions := by
    intro W hW
    obtain ⟨hforce, hC⟩ := mem_filter.mp hW
    obtain ⟨S, hS, u, w, hu, huw, rfl⟩ := (white_step H).mp hforce
    have hsub := restrict_first_residue (C := C) (k := 3) (by decide) hu hC
    have hSF : S ∈ F := mem_filter.mpr ⟨mem_filter.mpr ⟨hS, hsub⟩, u, hu⟩
    have heq : source S = u := productive_center_unique H hH hS (hsource hSF) hu
    have hwS : w ∉ S := fun hw =>
      ((SimpleGraph.compl_adj H u w).mp huw).2
        ((SimpleGraph.mem_neighborFinset H u w).mp (hu hw))
    exact mem_biUnion.mpr ⟨S, hSF, mem_image.mpr
      ⟨w, mem_compl.mpr (by simp [heq, huw.ne.symm, hwS]), rfl⟩⟩
  have hcount (S : Finset V) (hS : S ∈ F) :
      (extensions S).card ≤ Fintype.card V - 4 := by
    have hc := (mem_whiteSets.mp (mem_filter.mp (mem_filter.mp hS).1).1).1
    have hnot : source S ∉ S := fun h =>
      H.irrefl ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsource hS h))
    exact card_image_le.trans (by rw [card_compl, card_insert_of_notMem hnot, hc])
  calc
    componentCount H 4 C ≤ (F.biUnion extensions).card := card_le_card hcover
    _ ≤ ∑ S ∈ F, (extensions S).card := card_biUnion_le
    _ ≤ ∑ _ ∈ F, (Fintype.card V - 4) := sum_le_sum hcount
    _ = _ := by simp [F, Nat.mul_comm]

#print axioms productive_center_unique
#print axioms quadruples_le
/-- Pairs contained in at least one productive triple of the component. -/
noncomputable def productivePairs (H : SimpleGraph V) [DecidableRel H.Adj]
    (C : H.ConnectedComponent) : Finset (Finset V) := by
  classical
  exact (extendible H C 3).biUnion (·.powersetCard 2)

theorem productive_pair_viable {H : SimpleGraph V} [DecidableRel H.Adj]
    {C : H.ConnectedComponent} {P : Finset V} (hP : P ∈ productivePairs H C) :
    P ∈ extendible H C 2 := by
  classical
  obtain ⟨S, hS, hp⟩ := mem_biUnion.mp hP
  obtain ⟨hPS, hcard⟩ := mem_powersetCard.mp hp
  obtain ⟨hi, u, hu⟩ := mem_filter.mp hS
  obtain ⟨hW, hsub⟩ := mem_filter.mp hi
  have hf := (mem_whiteSets.mp hW).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_whiteSets.mpr ⟨hcard, ?_⟩,
    hPS.trans hsub⟩, u, hPS.trans hu⟩
  intro a
  apply Black.mono _ (hf a)
  simpa only [coe_compl, Set.compl_subset_compl] using coe_subset.mpr hPS

/-- Distinct productive triples can be assigned distinct centers in their component. -/
theorem productive_le_order (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (C : H.ConnectedComponent) :
    (extendible H C 3).card ≤ (vertices H C).card := by
  classical
  have hcover : extendible H C 3 ⊆ (vertices H C).image (fun u => H.neighborFinset u) := by
    intro S hS
    obtain ⟨hi, u, hu⟩ := (mem_productive H hH C S).mp hS
    have ⟨hf, hsub⟩ := mem_filter.mp hi
    have hne := card_pos.mp (by rw [(mem_whiteSets.mp hf).1]; decide)
    exact mem_image.mpr ⟨u, center_in_vertices hne hsub (hu ▸ Subset.rfl), hu⟩
  exact (card_le_card hcover).trans card_image_le

#print axioms productive_le_order

theorem card_productive_supersets_le_two {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3)
    {C : H.ConnectedComponent} {P : Finset V} (hP : P ∈ whiteSets Hᶜ 2) :
    ((extendible H C 3).filter (P ⊆ ·)).card ≤ 2 := by
  classical
  let A := univ.filter fun u => P ⊆ H.neighborFinset u
  have hh : (extendible H C 3).filter (P ⊆ ·) ⊆
      A.image (fun u => H.neighborFinset u) := by
    intro S hS
    obtain ⟨ht, hsub⟩ := mem_filter.mp hS
    obtain ⟨_, u, rfl⟩ := (mem_productive H hH C S).mp ht
    exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hsub⟩, rfl⟩
  exact (card_le_card hh).trans (card_image_le.trans (common_neighbors_le_two H hH hP))

/-- Each productive pair is eligible, and counting productive triple–pair incidences
gives at least three distinct pairs per two productive triples. -/
theorem productive_pair_bounds (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (C : H.ConnectedComponent) :
    3 * (extendible H C 3).card ≤ 2 * (productivePairs H C).card ∧
      (productivePairs H C).card ≤ (extendible H C 2).card := by
  classical
  let T := extendible H C 3
  let P := productivePairs H C
  refine ⟨?_, card_le_card fun _ h => productive_pair_viable h⟩
  have hcount (p : Finset V) (hp : p ∈ P) : (T.filter (p ⊆ ·)).card ≤ 2 := by
    have hPair : p ∈ whiteSets Hᶜ 2 :=
      (mem_filter.mp (mem_filter.mp (productive_pair_viable hp)).1).1
    exact card_productive_supersets_le_two hH hPair
  have hrow (S : Finset V) (hS : S ∈ T) : (P.filter (· ⊆ S)).card = 3 := by
    have heq : P.filter (· ⊆ S) = S.powersetCard 2 := by
      ext p
      rw [mem_filter, mem_powersetCard]
      constructor
      · intro ⟨hp, hsub⟩
        exact ⟨hsub, (mem_whiteSets.mp
          (mem_filter.mp (mem_filter.mp (productive_pair_viable hp)).1).1).1⟩
      · intro hp
        exact ⟨mem_biUnion.mpr ⟨S, hS, mem_powersetCard.mpr hp⟩, hp.1⟩
    have hc := (mem_whiteSets.mp (mem_filter.mp (mem_filter.mp hS).1).1).1
    rw [heq, card_powersetCard, hc]
    decide
  calc
    3 * T.card = ∑ S ∈ T, (P.filter (· ⊆ S)).card := by
      rw [sum_const_nat hrow, Nat.mul_comm]
    _ = ∑ p ∈ P, (T.filter (p ⊆ ·)).card := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ ≤ ∑ _ ∈ P, 2 := sum_le_sum hcount
    _ = 2 * P.card := by simp [Nat.mul_comm]

#print axioms productive_pair_bounds
theorem contributes_of_residue {H : SimpleGraph V} [DecidableRel H.Adj]
    {C : H.ConnectedComponent} {P : Finset V} {u w : V}
    (hP : P ∈ internal H C 2) (hu : P ⊆ H.neighborFinset u) (hw : Hᶜ.Adj u w) :
    insert w P ∈ componentFamily H 3 C := by
  classical
  obtain ⟨hforce, hsub⟩ := mem_filter.mp hP
  refine mem_filter.mpr ⟨(white_step H).mpr ⟨P, hforce, u, w, hu, hw, rfl⟩, ?_⟩
  have hp : P ⊆ inComponent H C (insert w P) := by
    rw [restrict_eq]
    exact subset_inter (subset_insert _ _) hsub
  simpa [(mem_whiteSets.mp hforce).1] using card_le_card hp

private theorem productive_extension {H : SimpleGraph V} [DecidableRel H.Adj]
    {C : H.ConnectedComponent} {P S : Finset V} {u w : V}
    (hP : P ∈ internal H C 2) (hS : S ∈ internal H C 3)
    (hPS : P ⊆ S) (hu : H.neighborFinset u = S) (hwP : w ∉ P) (hwu : w ≠ u) :
    insert w P ∈ componentFamily H 3 C := by
  classical
  by_cases hwS : w ∈ S
  · have hc₂ := (mem_whiteSets.mp (mem_filter.mp hP).1).1
    have hc₃ := (mem_whiteSets.mp (mem_filter.mp hS).1).1
    have he : insert w P = S := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hwS, hPS⟩) (by rw [card_insert_of_notMem hwP, hc₂, hc₃])
    rw [he]
    refine mem_filter.mpr ⟨(mem_filter.mp hS).1, ?_⟩
    rw [restrict_eq, inter_eq_left.mpr (mem_filter.mp hS).2, hc₃]
    decide
  · refine contributes_of_residue hP (hu ▸ hPS) ((SimpleGraph.compl_adj H u w).mpr
      ⟨hwu.symm, fun ha => hwS (hu ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr ha)⟩)

theorem count_productive_extensions (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (hn : 5 ≤ Fintype.card V)
    (C : H.ConnectedComponent) (P : Finset V) (hp : P ∈ productivePairs H C) :
    Fintype.card V - 4 + ((extendible H C 3).filter (P ⊆ ·)).card ≤
      ((componentFamily H 3 C).filter (P ⊆ ·)).card := by
  classical
  let F := (extendible H C 3).filter (P ⊆ ·)
  let W := (componentFamily H 3 C).filter (P ⊆ ·)
  have hp' := (mem_filter.mp (productive_pair_viable hp)).1
  have hc := (mem_whiteSets.mp (mem_filter.mp hp').1).1
  obtain ⟨S, hS, hPS⟩ := mem_biUnion.mp hp
  have hf : S ∈ F := mem_filter.mpr ⟨hS, (mem_powersetCard.mp hPS).1⟩
  obtain ⟨hS', u, hu⟩ := (mem_productive H hH C S).mp hS
  have huP : u ∉ P := fun h => H.irrefl
    ((SimpleGraph.mem_neighborFinset _ _ _).mp (hu ▸ (mem_filter.mp hf).2 h))
  have hcount (A : Finset V) (hA : ∀ w ∈ A, w ∉ P)
      (hgood : ∀ w ∈ A, insert w P ∈ componentFamily H 3 C) : A.card ≤ W.card :=
    card_le_card_of_injOn (fun w => insert w P)
      (fun w hw => mem_filter.mpr ⟨hgood w hw, subset_insert _ _⟩)
      (by
        intro w hw z hz he
        change insert w P = insert z P at he
        have hm : w ∈ insert z P := by rw [← he]; exact mem_insert_self _ _
        exact (mem_insert.mp hm).resolve_right (hA w hw))
  by_cases hF : F.card ≤ 1
  · have hle := hcount (insert u P)ᶜ (fun w hw h => (mem_compl.mp hw) (mem_insert_of_mem h))
      (fun w hw => productive_extension hp' hS' (mem_filter.mp hf).2 hu
        (fun h => (mem_compl.mp hw) (mem_insert_of_mem h))
        (fun h => (mem_compl.mp hw) (mem_insert.mpr (Or.inl h))))
    rw [card_compl, card_insert_of_notMem huP, hc] at hle
    change Fintype.card V - 4 + F.card ≤ W.card
    omega
  · have h₂ := card_productive_supersets_le_two hH (C := C) (mem_filter.mp hp').1
    change F.card ≤ 2 at h₂
    have hF₂ : F.card = 2 := by omega
    have hother : (F.erase S).Nonempty := by rw [← card_pos, card_erase_of_mem hf, hF₂]; decide
    obtain ⟨T, hT⟩ := hother
    obtain ⟨hTS, hTF⟩ := mem_erase.mp hT
    obtain ⟨hT', v, hv⟩ := (mem_productive H hH C T).mp (mem_filter.mp hTF).1
    have huv : u ≠ v := fun h => hTS (hv.symm.trans (h ▸ hu))
    have hle := hcount Pᶜ (fun _ => mem_compl.mp) fun w hw => by
      by_cases hwu : w = u
      · subst w
        exact productive_extension hp' hT' (mem_filter.mp hTF).2 hv (mem_compl.mp hw) huv
      · exact productive_extension hp' hS' (mem_filter.mp hf).2 hu (mem_compl.mp hw) hwu
    rw [card_compl, hc] at hle
    change Fintype.card V - 4 + F.card ≤ W.card
    omega

/-- Successful triple incidences with productive pairs bound the rank-three component count. -/
theorem productive_incidence (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (hn : 5 ≤ Fintype.card V)
    (C : H.ConnectedComponent) :
    (Fintype.card V - 4) * (productivePairs H C).card + 3 * (extendible H C 3).card ≤
      3 * componentCount H 3 C := by
  classical
  let P := productivePairs H C
  let T := extendible H C 3
  let W := componentFamily H 3 C
  have hp2 {p : Finset V} (hp : p ∈ P) : p.card = 2 :=
    (mem_whiteSets.mp (mem_filter.mp (mem_filter.mp (productive_pair_viable hp)).1).1).1
  have count_row {S : Finset V} (hS : S ∈ T) : (P.filter (· ⊆ S)).card = 3 := by
    have heq : P.filter (· ⊆ S) = S.powersetCard 2 := by
      ext p
      rw [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, hp2 h.1⟩,
        fun h => ⟨mem_biUnion.mpr ⟨S, hS, mem_powersetCard.mpr h⟩, h.1⟩⟩
    rw [heq, card_powersetCard, (mem_whiteSets.mp (mem_filter.mp (mem_filter.mp hS).1).1).1]
    decide
  have swapSum (A : Finset (Finset V)) :
      (∑ p ∈ P, (A.filter (p ⊆ ·)).card) = ∑ a ∈ A, (P.filter (· ⊆ a)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  calc
    _ = ∑ p ∈ P, (Fintype.card V - 4 + (T.filter (p ⊆ ·)).card) := by
      rw [sum_add_distrib, swapSum, sum_const_nat (fun _ => count_row)]
      simp [Nat.mul_comm, P, T]
    _ ≤ ∑ p ∈ P, (W.filter (p ⊆ ·)).card :=
      sum_le_sum fun p hp => count_productive_extensions H hH hn C p hp
    _ = ∑ a ∈ W, (P.filter (· ⊆ a)).card := swapSum W
    _ ≤ ∑ _ ∈ W, 3 := by
      apply sum_le_sum
      intro a ha
      have hsub : P.filter (· ⊆ a) ⊆ a.powersetCard 2 :=
        fun _ h => mem_powersetCard.mpr ⟨(mem_filter.mp h).2, hp2 (mem_filter.mp h).1⟩
      have hh := card_le_card hsub
      rwa [card_powersetCard, (mem_whiteSets.mp (mem_filter.mp ha).1).1] at hh
    _ = _ := by simp [W, componentCount, Nat.mul_comm]

#print axioms productive_incidence

/-- Subject to the component inequality up to order 34, the order-35 witness is minimal. -/
theorem order35_minimum_of_component_bound
    (hsmall : ∀ (n : ℕ), 5 ≤ n → n < 35 →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        (∀ u, (H.neighborFinset u).card ≤ 3) →
        ∀ C : H.ConnectedComponent,
          n.choose 2 * componentCount H 4 C ≤ componentCount H 3 C ^ 2) :
    IsLeast {n : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      (∀ u, (H.neighborFinset u).card ≤ 3) ∧
        ∃ i : ℕ, whiteCoefficient Hᶜ (i + 1) ^ 2 <
          whiteCoefficient Hᶜ i * whiteCoefficient Hᶜ (i + 2)} 35 := by
  constructor
  · obtain ⟨H, dec, hH, _, _, _, _, _, _, hfail⟩ := order35_exists
    exact ⟨H, dec, hH, 2, hfail⟩
  · rintro n ⟨H, dec, hH, i, hf⟩
    by_contra! hn
    have hn₅ : 5 ≤ n := by simpa using failure_order_ge_five H hH i hf
    obtain rfl := failure_rank_three H hH i hf
    have hbound := component_bound H (by simpa using hsmall n hn₅ hn H hH)
    exact (not_lt_of_ge hbound) hf

#print axioms order35_minimum_of_component_bound


section LocalFamily

open SimpleGraph

variable {U : Type*} [Fintype U] [DecidableEq U]
variable (K : SimpleGraph U) [DecidableRel K.Adj]

/-- Internal white sets of rank `k + 1`, with the singleton step supplied by the ambient
degree bound. Each later step uses a source inside this graph. -/
def localFamily : ℕ → Finset (Finset U)
  | 0 => univ.image fun u => {u}
  | k + 1 => univ.biUnion fun u =>
      ((localFamily k).filter (· ⊆ K.neighborFinset u)).biUnion fun S =>
        (Kᶜ.neighborFinset u).image fun w => insert w S

/-- Local successful sets with a common neighbor, allowing an outside extension. -/
def localResidues (k : ℕ) : Finset (Finset U) :=
  (localFamily K k).filter fun S => ∃ u, S ⊆ K.neighborFinset u

private def componentEmbedding {H : SimpleGraph V} {C : H.ConnectedComponent}
    (e : K ≃g C.toSimpleGraph) : U ↪ V :=
  e.toEquiv.toEmbedding.trans (Function.Embedding.subtype C.supp)

omit [DecidableEq V] [Fintype U] [DecidableEq U] [DecidableRel K.Adj] in
private theorem mem_range_componentEmbedding {H : SimpleGraph V} {C : H.ConnectedComponent}
    (e : K ≃g C.toSimpleGraph) (v : V) :
    v ∈ vertices H C ↔ ∃ u, componentEmbedding K e u = v := by
  rw [mem_vertices]
  constructor
  · intro hv
    let w : C := ⟨v, hv⟩
    exact ⟨e.symm w, congrArg Subtype.val (e.apply_symm_apply w)⟩
  · rintro ⟨u, rfl⟩
    exact (e u).property

omit [DecidableEq V] [DecidableEq U] in
private theorem map_subset_neighbors {H : SimpleGraph V} [DecidableRel H.Adj]
    {C : H.ConnectedComponent} (e : K ≃g C.toSimpleGraph) (u : U) (S : Finset U) :
    S.map (componentEmbedding K e) ⊆ H.neighborFinset (componentEmbedding K e u) ↔
      S ⊆ K.neighborFinset u := by
  simp only [Finset.subset_iff, Finset.forall_mem_map, mem_neighborFinset]
  exact forall_congr' fun v => imp_congr_right fun _ => e.map_rel_iff

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [DecidableRel K.Adj] in
private theorem map_compl_adj {H : SimpleGraph V} {C : H.ConnectedComponent}
    (e : K ≃g C.toSimpleGraph) (u v : U) :
    Hᶜ.Adj (componentEmbedding K e u) (componentEmbedding K e v) ↔ Kᶜ.Adj u v := by
  rw [compl_adj, compl_adj]
  exact and_congr (not_congr (componentEmbedding K e).injective.eq_iff)
    (not_congr e.map_rel_iff)

private theorem localFamily_image {H : SimpleGraph V} [DecidableRel H.Adj]
    {C : H.ConnectedComponent} (e : K ≃g C.toSimpleGraph)
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (hn : 5 ≤ Fintype.card V) (k : ℕ) :
    (localFamily K k).image (Finset.map (componentEmbedding K e)) =
      internal H C (k + 1) := by
  classical
  let f := componentEmbedding K e
  have hf (v : V) : v ∈ vertices H C ↔ ∃ u, f u = v :=
    mem_range_componentEmbedding K e v
  induction k with
  | zero =>
    ext W
    rw [mem_internal_one H hH hn]
    simp only [localFamily, mem_image, mem_univ, true_and, exists_exists_eq_and, map_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨f u, (hf _).2 ⟨u, rfl⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, rfl⟩ := (hf v).1 hv
      exact ⟨u, rfl⟩
  | succ k ih =>
    ext W
    rw [mem_internal_succ H C (by omega), ← ih]
    simp only [localFamily, mem_image, mem_biUnion, mem_filter, mem_univ, true_and,
      mem_neighborFinset]
    constructor
    · rintro ⟨_, ⟨u, S, ⟨hS, hSu⟩, w, hw, rfl⟩, rfl⟩
      exact ⟨S.map f, ⟨S, hS, rfl⟩, f u, (hf _).2 ⟨u, rfl⟩, f w, (hf _).2 ⟨w, rfl⟩,
        (map_subset_neighbors K e u S).2 hSu, (map_compl_adj K e u w).2 hw, map_insert _ _ _⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, u, hu, w, hw, hSu, hadj, rfl⟩
      obtain ⟨a, rfl⟩ := (hf u).1 hu
      obtain ⟨b, rfl⟩ := (hf w).1 hw
      exact ⟨insert b S, ⟨a, S, ⟨hS, (map_subset_neighbors K e a S).1 hSu⟩, b,
        (map_compl_adj K e a b).1 hadj, rfl⟩, map_insert _ _ _⟩

private theorem localResidues_image {H : SimpleGraph V} [DecidableRel H.Adj]
    {C : H.ConnectedComponent} (e : K ≃g C.toSimpleGraph)
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (hn : 5 ≤ Fintype.card V) (k : ℕ) :
    (localResidues K k).image (Finset.map (componentEmbedding K e)) =
      extendible H C (k + 1) := by
  classical
  ext W
  have hlocal := localFamily_image K e hH hn k
  constructor
  · intro h
    obtain ⟨S, hS, rfl⟩ := mem_image.mp h
    obtain ⟨hm, u, hu⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hlocal ▸ mem_image.mpr ⟨S, hm, rfl⟩,
      componentEmbedding K e u, (map_subset_neighbors K e u S).2 hu⟩
  · intro h
    obtain ⟨hi, u, hu⟩ := mem_filter.mp h
    obtain ⟨S, hS, rfl⟩ := mem_image.mp (hlocal.symm ▸ hi)
    have hWmem := mem_filter.mp hi
    have hne := card_pos.mp (by rw [(mem_whiteSets.mp hWmem.1).1]; omega)
    have hcenter := center_in_vertices hne hWmem.2 hu
    obtain ⟨a, rfl⟩ := (mem_range_componentEmbedding K e u).1 hcenter
    exact mem_image.mpr ⟨S, mem_filter.mpr ⟨hS, a, (map_subset_neighbors K e a S).1 hu⟩, rfl⟩

/-- A graph isomorphism to a complement component gives its rank counts from the
local families and the ambient number of outside vertices. -/
theorem component_count_of_iso {H : SimpleGraph V} [DecidableRel H.Adj]
    {C : H.ConnectedComponent} (e : K ≃g C.toSimpleGraph)
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (hn : 5 ≤ Fintype.card V)
    (k : ℕ) (hk : 1 ≤ k) :
    componentCount H (k + 1 + 1) C = (localFamily K (k + 1)).card +
      (Fintype.card V - Fintype.card U) * (localResidues K k).card := by
  classical
  have hcard : (vertices H C).card = Fintype.card U := by
    have he : univ.map (componentEmbedding K e) = vertices H C := by
      ext v
      simp [mem_range_componentEmbedding K e v]
    rw [← he, card_map, card_univ]
  rw [component_count_succ H C (by omega), hcard,
    ← localFamily_image K e hH hn, ← localResidues_image K e hH hn,
    card_image_of_injective _ (Finset.map_injective _), card_image_of_injective _ (Finset.map_injective _)]

#print axioms component_count_of_iso

end LocalFamily

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts
