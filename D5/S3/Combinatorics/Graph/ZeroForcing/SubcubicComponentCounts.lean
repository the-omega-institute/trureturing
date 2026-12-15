/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts
   mirror-E: none
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite]
   utility: none
   digest: The contributions from complement components are affine in the number of outside vertices. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicLogConcavity

/-! # Internal white sets and their extensions outside a complement component -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts

open Finset SubcubicLogConcavity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex set of a complement component. -/
noncomputable def vertices (H : SimpleGraph V) (C : H.ConnectedComponent) : Finset V :=
  inComponent H C univ

omit [DecidableEq V] in
private theorem mem_vertices (H : SimpleGraph V) (C : H.ConnectedComponent) (v : V) :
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

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts
