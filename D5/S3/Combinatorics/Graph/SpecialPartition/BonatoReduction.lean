/- GID: D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The connected graphs in Bonato’s construction admit special partitions exactly when the input graph has a triangle factor. -/

import D5.S3.Combinatorics.Graph.SpecialPartition.CliquePadding
import D5.S3.Combinatorics.Graph.SpecialPartition.ForcingTree
import D5.S3.Combinatorics.Graph.SpecialPartition.RootedAttachment
import D5.S3.Combinatorics.Graph.SpecialPartition.UniformSubdivision
import D5.S3.Combinatorics.Graph.TriangleFactors.Basic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SpecialPartition.Bonato

open Finset
open D5.S3.Combinatorics.Graph.TriangleFactors.MagyarMartinTriangleFactors
open scoped ENat Classical

/-- The stem and branch lengths of the forcing tree. -/
abbrev branchLength (d : ℕ) := d / 2 + 1
abbrev stemLength (d : ℕ) := d - branchLength d
abbrev extraLeaves (k d : ℕ) := k - branchLength d - 1

private theorem branch_ge_two {d : ℕ} (hd : 2 ≤ d) : 2 ≤ branchLength d := by
  unfold branchLength
  omega

private theorem branch_lt_k {k d : ℕ} (hupper : d ≤ 2 * k - 3) (hk : 3 ≤ k) :
    1 + branchLength d ≤ k := by
  unfold branchLength
  omega

private theorem stem_add_branch {d : ℕ} (hd : 2 ≤ d) : stemLength d + branchLength d = d := by
  unfold stemLength branchLength
  omega

private theorem lt_twice_branch (d : ℕ) : d < 2 * branchLength d := by
  unfold branchLength
  omega

namespace Attachment

open SimpleGraph.RootedAttachment

variable {V A : Type*} (C : SimpleGraph (V ⊕ A)) (k d : ℕ)

abbrev Gadget (k d : ℕ) := ForcingTree.Vertex (stemLength d) (branchLength d) (extraLeaves k d)

private def root (_ : A) : Gadget k d := ForcingTree.root

private def tree (_ : A) : SimpleGraph (Gadget k d) :=
  ForcingTree.tree (stemLength d) (branchLength d) (extraLeaves k d)

abbrev AttachedVertex (V A : Type*) (k d : ℕ) :=
  SimpleGraph.RootedAttachment.Vertex (V ⊕ A) (fun _ : A => Gadget k d) (root k d)

open SimpleGraph in
/-- Attach one forcing tree to each right-hand vertex of the core. -/
noncomputable def attachedGraph : SimpleGraph (AttachedVertex V A k d) :=
  RootedAttachment.graph Function.Embedding.inr (root k d) C (tree k d)

def old : V ↪ AttachedVertex V A k d := Function.Embedding.inl.trans Function.Embedding.inl

private noncomputable def embed (i : A) : Gadget k d ↪ AttachedVertex V A k d :=
  ⟨fiber Function.Embedding.inr (root k d) i,
    fiber_injective Function.Embedding.inr (root k d) i⟩

private theorem fiber_distance (i : A) (x y : Gadget k d) :
    (attachedGraph C k d).edist (embed k d i x) (embed k d i y) = (tree k d i).edist x y :=
  edist_fiber Function.Embedding.inr (root k d) C (tree k d) i x y

theorem attached_old_distance (u v : V) :
    (attachedGraph C k d).edist (old k d u) (old k d v) = C.edist (.inl u) (.inl v) :=
  edist_core Function.Embedding.inr (root k d) C (tree k d) (.inl u) (.inl v)

private noncomputable def region (i : A) : Finset (AttachedVertex V A k d) :=
  univ.map (embed k d i)

private theorem mem_region (i : A) (z : AttachedVertex V A k d) :
    z ∈ region k d i ↔ coreRetract Function.Embedding.inr (root k d) z = Sum.inr i := by
  have hr := mem_range_fiber_iff (V := V ⊕ A) Function.Embedding.inr (root k d) i z
  have hm : z ∈ region k d i ↔ z ∈ Set.range (fiber Function.Embedding.inr (root k d) i) := by
    simp [region, embed, Set.mem_range]
  exact hm.trans hr

private theorem cover [Fintype V] [Fintype A] [DecidableEq (AttachedVertex V A k d)] :
    (univ : Finset V).map (old k d) ∪ (univ : Finset A).biUnion (region k d) = univ := by
  apply eq_univ_of_forall
  rintro ((v | i) | ⟨i, x, hx⟩)
  · exact mem_union_left _ (mem_map.mpr ⟨v, mem_univ _, rfl⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, (mem_region k d i _).mpr rfl⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, (mem_region k d i _).mpr rfl⟩)

private theorem disjoint_old [Fintype V] [Fintype A] [DecidableEq (AttachedVertex V A k d)] :
    Disjoint ((univ : Finset V).map (old k d)) ((univ : Finset A).biUnion (region k d)) := by
  refine disjoint_left.mpr fun z hz hregion => ?_
  obtain ⟨v, _, rfl⟩ := mem_map.mp hz
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hregion
  have heq : (Sum.inl v : V ⊕ A) = Sum.inr i := (mem_region k d i _).mp hi
  cases heq

private theorem disjoint_regions (indices : Finset A) :
    (↑indices : Set A).PairwiseDisjoint (region (V := V) k d) := by
  intro i _ j _ hij
  refine disjoint_left.mpr fun z hi hj => ?_
  have heq : (Sum.inr i : V ⊕ A) = Sum.inr j :=
    ((mem_region k d i z).mp hi).symm.trans ((mem_region k d j z).mp hj)
  exact hij (Sum.inr.inj heq)

private noncomputable def tips {d : ℕ} (k : ℕ) (hd : 2 ≤ d) (i : A) :
    Finset (AttachedVertex V A k d) :=
  univ.map (show Fin (stemLength d + 1) ↪ AttachedVertex V A k d from
    ⟨fun j => embed k d i (ForcingTree.tip (branch_ge_two hd) j),
      fun _ _ h => by
        have h := (embed k d i).injective h
        injection h with h
        exact congrArg Prod.fst h⟩)

private theorem card_region (i : A) (hk : 3 ≤ k) (hupper : d ≤ 2 * k - 3) :
    (region (V := V) k d i).card = (stemLength d + 1) * k := by
  rw [region, card_map, card_univ]
  exact ForcingTree.order k (branch_lt_k hupper hk) rfl

private theorem forcing [Fintype V] [Fintype A] [DecidableEq (AttachedVertex V A k d)]
    (hk : 3 ≤ k) (hd : 2 ≤ d) (hupper : d ≤ 2 * k - 3) (i : A) :
    ForcingRegion (attachedGraph C k d) k d univ (region k d i) (tips k hd i) := by
  have hb := branch_ge_two hd
  refine ⟨subset_univ _, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, _, rfl⟩ := mem_map.mp ht
    exact mem_map.mpr ⟨ForcingTree.tip hb j, mem_univ _, rfl⟩
  · rw [card_region k d i hk hupper, tips, card_map, card_univ, Fintype.card_fin]
  · intro t ht z _ hz
    obtain ⟨j, _, rfl⟩ := mem_map.mp ht
    apply lt_edist_outside Function.Embedding.inr (root k d) C (tree k d) i
      (ForcingTree.tip hb j)
    · change (ForcingTree.tree _ _ _).edist (ForcingTree.tip hb j) ForcingTree.root = _
      rw [ForcingTree.tip_root_exact, stem_add_branch hd]
    · rintro ⟨x, rfl⟩
      exact hz (mem_map.mpr ⟨x, mem_univ _, rfl⟩)
  · intro t ht u hu hne
    obtain ⟨j, _, rfl⟩ := mem_map.mp ht
    obtain ⟨j', _, rfl⟩ := mem_map.mp hu
    have hj : j ≠ j' := fun h => hne (by rw [h])
    change (d : ℕ∞) < (attachedGraph C k d).edist
      (embed k d i (ForcingTree.tip hb j)) (embed k d i (ForcingTree.tip hb j'))
    rw [fiber_distance, tree, ForcingTree.tips_exact hb hj]
    exact ENat.natCast_lt_natCast.mpr (lt_twice_branch d)

private theorem local_partition [DecidableEq (AttachedVertex V A k d)]
    (hk : 3 ≤ k) (hd : 2 ≤ d) (hupper : d ≤ 2 * k - 3) (i : A) :
    ∃ P : Finpartition (region (V := V) k d i), GoodEqual (attachedGraph C k d) k d P := by
  let block (j : Fin (stemLength d + 1)) : Finset (AttachedVertex V A k d) :=
    (ForcingTree.part (b := branchLength d) (r := extraLeaves k d) j).map (embed k d i)
  let parts := univ.image block
  have hsize (j) : (block j).card = k := by
    change ((ForcingTree.part j).map (embed (V := V) k d i)).card = k
    rw [card_map]
    exact ForcingTree.part_size j k (branch_lt_k hupper hk) rfl
  have hsub : ∀ B ∈ parts, B ⊆ region k d i := by
    intro B hB
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    exact map_subset_map.mpr (subset_univ _)
  have hunique : ∀ z ∈ region k d i, ∃! B, B ∈ parts ∧ z ∈ B := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    let j := ForcingTree.partIndex x
    refine ⟨block j, ⟨mem_image.mpr ⟨j, mem_univ _, rfl⟩,
      mem_map.mpr ⟨x, (ForcingTree.mem_part j x).mpr rfl, rfl⟩⟩, ?_⟩
    rintro B ⟨hB, hx⟩
    obtain ⟨j', _, rfl⟩ := mem_image.mp hB
    obtain ⟨y, hy, heq⟩ := mem_map.mp hx
    have hyx := (embed k d i).injective heq
    subst y
    exact congrArg block ((ForcingTree.mem_part j' x).mp hy).symm
  have hnonempty : ∅ ∉ parts := by
    intro h
    obtain ⟨j, _, hj⟩ := mem_image.mp h
    have h := hsize j
    rw [hj, card_empty] at h
    omega
  refine ⟨Finpartition.ofExistsUnique parts hsub hunique hnonempty, ?_⟩
  intro B hB
  change B ∈ parts at hB
  obtain ⟨j, _, rfl⟩ := mem_image.mp hB
  refine ⟨hsize j, ?_⟩
  intro x hx y hy
  obtain ⟨x, hxPart, rfl⟩ := mem_map.mp hx
  obtain ⟨y, hyPart, rfl⟩ := mem_map.mp hy
  rw [fiber_distance, tree]
  exact (ForcingTree.part_diameter (branch_ge_two hd) j hxPart hyPart).trans_eq
    (congrArg (fun n : ℕ => (n : ℕ∞)) (stem_add_branch hd))

theorem card_attachedVertex [Fintype V] [Fintype A]
    (hk : 3 ≤ k) (hupper : d ≤ 2 * k - 3) :
    Fintype.card (AttachedVertex V A k d) =
      Fintype.card V + Fintype.card A * ((stemLength d + 1) * k) := by
  classical
  have h := congrArg Finset.card (cover (V := V) (A := A) k d)
  rw [card_union_of_disjoint (disjoint_old (V := V) (A := A) k d),
    card_map, card_univ, card_univ,
    card_biUnion (disjoint_regions (V := V) k d (univ : Finset A)),
    sum_congr rfl (fun i _ => card_region k d i hk hupper),
    sum_const, nsmul_eq_mul, card_univ] at h
  exact h.symm

theorem goodEqual_iff_old [Fintype V] [Fintype A] [DecidableEq (AttachedVertex V A k d)]
    (hk : 3 ≤ k) (hd : 2 ≤ d) (hupper : d ≤ 2 * k - 3) :
    (∃ P : Finpartition univ, GoodEqual (attachedGraph C k d) k d P) ↔
      ∃ P : Finpartition ((univ : Finset V).map (old k d)), GoodEqual (attachedGraph C k d) k d P := by
  choose localParts hlocal using local_partition (V := V) (A := A) C k d hk hd hupper
  exact goodEqual_univ_iff_old (attachedGraph C k d) k d _ univ (region k d) (tips k hd)
    (cover k d) (disjoint_old k d) (disjoint_regions k d _)
    (fun i _ => forcing C k d hk hd hupper i) (fun i _ => localParts i) (fun i _ => hlocal i)

theorem attached_connected (hd : 2 ≤ d) (hC : C.Connected) : (attachedGraph C k d).Connected := by
  let _ : Nonempty (V ⊕ A) := hC.nonempty
  have liftCore (x y : V ⊕ A) : (attachedGraph C k d).Reachable (.inl x) (.inl y) := by
    apply SimpleGraph.reachable_of_edist_ne_top
    rw [attachedGraph, edist_core]
    exact SimpleGraph.edist_ne_top_iff_reachable.mpr (hC.preconnected x y)
  have toCore (z : AttachedVertex V A k d) : ∃ x : V ⊕ A, (attachedGraph C k d).Reachable (.inl x) z := by
    rcases z with x | ⟨i, v, hv⟩
    · exact ⟨x, .rfl⟩
    · let j := ForcingTree.partIndex v
      have hstem : (tree k d i).edist (root k d i) (ForcingTree.stem j) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) (ForcingTree.stem_upper _ j (Nat.zero_le _))
      have hpart : (tree k d i).edist (ForcingTree.stem j) v ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) (ForcingTree.part_diameter
          (branch_ge_two hd) j ((ForcingTree.mem_part j _).mpr rfl)
          ((ForcingTree.mem_part j _).mpr rfl))
      have hreach : (tree k d i).Reachable (root k d i) v :=
        (SimpleGraph.reachable_of_edist_ne_top hstem).trans
          (SimpleGraph.reachable_of_edist_ne_top hpart)
      refine ⟨.inr i, SimpleGraph.reachable_of_edist_ne_top ?_⟩
      simpa [embed, fiber, hv] using
        (fiber_distance C k d i (root k d i) v).trans_ne
          (SimpleGraph.edist_ne_top_iff_reachable.mpr hreach)
  refine SimpleGraph.Connected.mk ?_
  intro x y
  obtain ⟨a, ha⟩ := toCore x
  obtain ⟨b, hb⟩ := toCore y
  exact ha.symm.trans ((liftCore a b).trans hb)

end Attachment

namespace Reduction

open D5.S3.Combinatorics.Graph.SpecialPartition.UniformSubdivision

variable {V : Type*} [Fintype V]

abbrev BaseVertex (V : Type*) (k m : ℕ) := PaddedVertex V k m ⊕ Fin k

/-- Complete the triangle-to-clique padding with a fresh clique and bridges. -/
def base (X : SimpleGraph V) (k m : ℕ) : SimpleGraph (BaseVertex V k m) :=
  connectedPadding (cliquePadding X k m) k

private noncomputable abbrev finiteOrder (U : Type*) [Fintype U] : LinearOrder U :=
  LinearOrder.lift' (Fintype.equivFin U) (Fintype.equivFin U).injective

abbrev Edges (X : SimpleGraph V) (k m : ℕ) :=
  @OrderedEdge _ (base X k m) (finiteOrder _)

private noncomputable def presentation (X : SimpleGraph V) (k m : ℕ) :
    EdgePresentation (base X k m) (Edges X k m) :=
  @orderedPresentation _ (base X k m) (finiteOrder _)

abbrev Sites (X : SimpleGraph V) (k d m : ℕ) := Edges X k m × Fin (d - 1)

abbrev Vertex (X : SimpleGraph V) (k d m : ℕ) :=
  Attachment.AttachedVertex (BaseVertex V k m) (Sites X k d m) k d

noncomputable instance (X : SimpleGraph V) (k m : ℕ) : Fintype (Edges X k m) := by
  classical
  unfold Edges OrderedEdge
  infer_instance

noncomputable def graph (X : SimpleGraph V) (k d m : ℕ) :
    SimpleGraph (Vertex X k d m) :=
  Attachment.attachedGraph ((presentation X k m).graph d) k d

theorem base_card {k m : ℕ} (hk : 3 ≤ k) (hm : Fintype.card V = 3 * m) :
    Fintype.card (BaseVertex V k m) = k * (m + 1) := by
  change Fintype.card (PaddedVertex V k m ⊕ Fin k) = _
  rw [card_connectedPaddingVertex, card_paddedVertex hk hm, Nat.mul_succ]

theorem card_vertex (X : SimpleGraph V) {k d m : ℕ}
    (hk : 3 ≤ k) (hm : Fintype.card V = 3 * m) (hupper : d ≤ 2 * k - 3) :
    Fintype.card (Vertex X k d m) =
      k * (m + 1 + Fintype.card (Edges X k m) * (d - 1) * (stemLength d + 1)) := by
  change Fintype.card (Attachment.AttachedVertex (BaseVertex V k m) (Edges X k m × Fin (d - 1)) k d) = _
  rw [Attachment.card_attachedVertex k d hk hupper, base_card hk hm,
    Fintype.card_prod, Fintype.card_fin]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  ac_rfl

theorem connected (X : SimpleGraph V) {k d m : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d) :
    (graph X k d m).Connected :=
  Attachment.attached_connected _ k d hd ((presentation X k m).connected hd
    (connectedPadding_connected _ (by omega)))

theorem old_distance (X : SimpleGraph V) {k d m : ℕ} (hd : 2 ≤ d)
    (u v : BaseVertex V k m) :
    (graph X k d m).edist (Attachment.old k d u) (Attachment.old k d v) =
      (d : ℕ∞) * (base X k m).edist u v := by
  rw [graph, Attachment.attached_old_distance]
  exact (presentation X k m).subdivision_edist_old hd u v

private theorem scale_le_iff {d : ℕ} (hd : 0 < d) (a : ℕ∞) :
    (d : ℕ∞) * a ≤ (d : ℕ∞) ↔ a ≤ 1 := by
  by_cases ha : a = ⊤
  · subst a
    simp [Nat.ne_of_gt hd]
  · rw [← ENat.natCast_toNat ha, ← Nat.cast_mul, ← Nat.cast_one (R := ℕ∞),
      ENat.natCast_le_natCast, ENat.natCast_le_natCast]
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left_iff hd : d * a.toNat ≤ d * 1 ↔ a.toNat ≤ 1)

theorem triangle_iff_special (X : SimpleGraph V) {k d m : ℕ}
    (hk : 3 ≤ k) (hd : 2 ≤ d) (hupper : d ≤ 2 * k - 3) (hm : Fintype.card V = 3 * m) :
    HasTriangleFactor X ↔ IsSpecial (graph X k d m) k d := by
  classical
  have hdiv : k ∣ Fintype.card (Vertex X k d m) := by
    rw [card_vertex X hk hm hupper]
    exact dvd_mul_right _ _
  have hnear (u v : BaseVertex V k m) :
      (graph X k d m).edist (Attachment.old k d u) (Attachment.old k d v) ≤ (d : ℕ∞) ↔
        u = v ∨ (base X k m).Adj u v := by
    rw [old_distance X hd, scale_le_iff (by omega), SimpleGraph.edist_le_one_iff_adj_or_eq, or_comm]
  calc
    HasTriangleFactor X ↔ HasCliqueFactor (cliquePadding X k m) k :=
      (cliquePadding_iff_triangleFactor X hk hm).symm
    _ ↔ HasCliqueFactor (base X k m) k :=
      (connectedPadding_iff_cliqueFactor _ (by omega)).symm
    _ ↔ ∃ P : Finpartition (univ.map (Attachment.old k d)), GoodEqual (graph X k d m) k d P :=
      hasCliqueFactor_iff_goodEqual_old _ _ _ hnear
    _ ↔ ∃ P : Finpartition univ, GoodEqual (graph X k d m) k d P :=
      (Attachment.goodEqual_iff_old ((presentation X k m).graph d) k d hk hd hupper).symm
    _ ↔ IsSpecial (graph X k d m) k d :=
      (isSpecial_iff_goodEqual_of_dvd _ (by omega) (by omega) hdiv).symm

theorem triangle_iff_special_one (X : SimpleGraph V) {k m : ℕ}
    (hk : 3 ≤ k) (hm : Fintype.card V = 3 * m) :
    HasTriangleFactor X ↔ IsSpecial (base X k m) k 1 := by
  classical
  have hdiv : k ∣ Fintype.card (BaseVertex V k m) := by
    rw [base_card hk hm]
    exact dvd_mul_right _ _
  have hnear (u v : BaseVertex V k m) :
      (base X k m).edist u v ≤ (1 : ℕ∞) ↔ u = v ∨ (base X k m).Adj u v :=
    SimpleGraph.edist_le_one_iff_adj_or_eq.trans or_comm
  have hb := hasCliqueFactor_iff_goodEqual_old (base X k m) (base X k m)
    (Function.Embedding.refl _) (k := k) (d := 1) hnear
  calc
    HasTriangleFactor X ↔ HasCliqueFactor (cliquePadding X k m) k :=
      (cliquePadding_iff_triangleFactor X hk hm).symm
    _ ↔ HasCliqueFactor (base X k m) k :=
      (connectedPadding_iff_cliqueFactor _ (by omega)).symm
    _ ↔ ∃ P : Finpartition univ, GoodEqual (base X k m) k 1 P := by
      exact Eq.mp (congrArg (fun s : Finset (BaseVertex V k m) =>
        HasCliqueFactor (base X k m) k ↔ ∃ P : Finpartition s, GoodEqual (base X k m) k 1 P)
        Finset.map_refl) hb
    _ ↔ IsSpecial (base X k m) k 1 :=
      (isSpecial_iff_goodEqual_of_dvd _ (by omega) (by decide) hdiv).symm

omit [Fintype V] in
theorem connected_one (X : SimpleGraph V) {k m : ℕ} (hk : 3 ≤ k) :
    (base X k m).Connected :=
  connectedPadding_connected _ (by omega)

end Reduction
end D5.S3.Combinatorics.Graph.SpecialPartition.Bonato
