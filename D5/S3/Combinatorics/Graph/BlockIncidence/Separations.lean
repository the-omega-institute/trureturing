/- GID: D5/S3/Combinatorics/Graph/BlockIncidence/Separations
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Incidence edge separations, leaf flowers and the core tree. -/

import D5.S3.Combinatorics.Graph.BlockIncidence.Construction

/-! # Incidence edge separations, leaf flowers and the core tree -/

open SimpleGraph
open D5.S3.Combinatorics.Graph.UnicyclicMinimization
  (BridgeSplit OnePoint connectedSetCount connectedSetsCard rootedCount)

namespace D5.S3.Combinatorics.Graph

universe u
variable {V : Type u}

open Implementation

namespace BlockIncidence

/-- Delete the incidence edge from vertex `x` to block `i`. -/
def deleteIncidenceEdge {G : SimpleGraph V} (D : BlockIncidence G) (x : V) (i : D.Index) :
    SimpleGraph (V ⊕ D.Index) :=
  (incidenceGraph D.bag).deleteEdges {s(Sum.inl x, Sum.inr i)}

/-- Original vertices in the component of the vertex endpoint. -/
def vertexSide {G : SimpleGraph V} (D : BlockIncidence G) (x : V) (i : D.Index) : Set V :=
  {v | (D.deleteIncidenceEdge x i).Reachable (.inl x) (.inl v)}

/-- Original vertices in the component of the block endpoint, with the root restored. -/
def blockSide {G : SimpleGraph V} (D : BlockIncidence G) (x : V) (i : D.Index) : Set V :=
  insert x {v | (D.deleteIncidenceEdge x i).Reachable (.inr i) (.inl v)}

/-- The induced sides of an incidence edge and their reconstruction in the original graph. -/
structure EdgeSeparation {G : SimpleGraph V} (D : BlockIncidence G) (x : V) (i : D.Index) where
  onePoint : OnePoint (D.vertexSide x i) (D.blockSide x i) V
  left_apply : ∀ v, onePoint.left v = v.val
  right_apply : ∀ v, onePoint.right v = v.val
  root : onePoint.left onePoint.a = x
  cover : D.vertexSide x i ∪ D.blockSide x i = Set.univ
  overlap : D.vertexSide x i ∩ D.blockSide x i = {x}
  vertex_bag_subset : ∀ ⦃j : D.Index⦄,
    (D.deleteIncidenceEdge x i).Reachable (.inl x) (.inr j) → D.bag j ⊆ D.vertexSide x i
  block_bag_subset : ∀ ⦃j : D.Index⦄,
    (D.deleteIncidenceEdge x i).Reachable (.inr i) (.inr j) → D.bag j ⊆ D.blockSide x i
  no_cross : ∀ ⦃v w : V⦄, v ∈ D.vertexSide x i \ D.blockSide x i →
    w ∈ D.blockSide x i \ D.vertexSide x i → ¬ G.Adj v w
  graph_eq : G = onePoint.graph (G.induce (D.vertexSide x i)) (G.induce (D.blockSide x i))
  vertex_connected : (G.induce (D.vertexSide x i)).Connected
  block_connected : (G.induce (D.blockSide x i)).Connected
  vertex_nontrivial : Nontrivial (D.vertexSide x i)
  block_nontrivial : Nontrivial (D.blockSide x i)

/-- Cutting an incidence edge at a cut vertex gives two nontrivial connected induced
subgraphs on the original vertices, glued by the subtype inclusions at that vertex. -/
def edgeSeparation [Finite V] {G : SimpleGraph V} (D : BlockIncidence G) (hG : G.Connected)
    {x : V} {i : D.Index} (hxi : x ∈ D.bag i)
    (hx : ¬ (G.induce ({x}ᶜ : Set V)).Connected) : D.EdgeSeparation x i := by
  classical
  let T := incidenceGraph D.bag
  have he : T.Adj (.inl x) (.inr i) := hxi
  have hb := isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic he
  let split := BridgeSplit.ofBridge he hb
  let A := D.vertexSide x i
  let B := D.blockSide x i
  have hxA : x ∈ A := split.source
  have hxB : x ∈ B := Set.mem_insert _ _
  have hsides := BridgeSplit.ofBridge_compl_eq D.isTree.connected he hb
  have memB (v : V) : v ∈ B ↔ v = x ∨ Sum.inl v ∉ split.side := by
    have hv := Set.ext_iff.mp hsides (Sum.inl v)
    exact Set.mem_insert_iff.trans (or_congr Iff.rfl hv.symm)
  have covers (v : V) : v ∈ A ∨ v ∈ B := by
    by_cases hv : v ∈ A
    · exact Or.inl hv
    · exact Or.inr ((memB v).mpr (Or.inr hv))
  have onlyRoot {v : V} (hvA : v ∈ A) (hvB : v ∈ B) : v = x :=
    ((memB v).mp hvB).resolve_right (not_not_intro hvA)
  have bagLeft {j : D.Index} (hj : Sum.inr j ∈ split.side) : D.bag j ⊆ A := by
    intro v hv
    by_contra hn
    have h : T.Adj (.inr j) (.inl v) := hv
    exact Sum.inr_ne_inl ((split.cross hj hn).mp h).1
  have bagRight {j : D.Index} (hj : Sum.inr j ∉ split.side) : D.bag j ⊆ B := by
    intro v hv
    apply (memB v).mpr
    by_cases hvA : v ∈ A
    · have h : T.Adj (.inl v) (.inr j) := hv
      exact Or.inl (Sum.inl.inj ((split.cross hvA hj).mp h).1)
    · exact Or.inr hvA
  have edgeCover {v w : V} (h : G.Adj v w) :
      (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B) := by
    obtain ⟨j, hv, hw⟩ := D.cover_edge h
    by_cases hj : Sum.inr j ∈ split.side
    · exact Or.inl ⟨bagLeft hj hv, bagLeft hj hw⟩
    · exact Or.inr ⟨bagRight hj hv, bagRight hj hw⟩
  let p := inducedOnePoint hxA hxB covers (fun {_} => onlyRoot)
  have graph_eq : G = p.graph (G.induce A) (G.induce B) :=
    inducedOnePoint_graph hxA hxB covers (fun {_} => onlyRoot) (fun {_ _} => edgeCover)
  have hfull := (p.graph (G.induce A) (G.induce B)).induceUnivIso.connected_iff.mpr (graph_eq ▸ hG)
  have hA := p.connected_left (G.induce A) (G.induce B) hfull ⟨p.a, Set.mem_univ _⟩
  have hB := p.connected_right (G.induce A) (G.induce B) hfull ⟨p.b, Set.mem_univ _⟩
  rw [Set.preimage_univ] at hA hB
  have nontrivialSide {S : Set V} {j : D.Index} (hsub : D.bag j ⊆ S) : Nontrivial S := by
    let := nontrivial_of_two_le (D.block j).card
    exact (Set.inclusion_injective hsub).nontrivial
  have vertexNontrivial : Nontrivial A := by
    obtain ⟨j, k, hjk, hj, hk⟩ := (D.cut_iff x).mp hx
    have hother : ∃ j, j ≠ i ∧ x ∈ D.bag j := by
      by_cases hji : j = i
      · exact ⟨k, fun hki => hjk (hji.trans hki.symm), hk⟩
      · exact ⟨j, hji, hj⟩
    obtain ⟨l, hli, hxl⟩ := hother
    apply nontrivialSide (j := l)
    apply bagLeft
    by_contra hl
    have h : T.Adj (.inl x) (.inr l) := hxl
    exact hli (Sum.inr.inj ((split.cross split.source hl).mp h).2)
  refine
    { onePoint := p
      left_apply := fun _ => rfl
      right_apply := fun _ => rfl
      root := rfl
      cover := Set.eq_univ_of_forall covers
      overlap := ?_
      vertex_bag_subset := fun {_} hj => bagLeft hj
      block_bag_subset := fun {j} hj => bagRight ((Set.ext_iff.mp hsides (.inr j)).mpr hj)
      no_cross := ?_
      graph_eq := graph_eq
      vertex_connected := (G.induce A).induceUnivIso.connected_iff.mp hA
      block_connected := (G.induce B).induceUnivIso.connected_iff.mp hB
      vertex_nontrivial := vertexNontrivial
      block_nontrivial := nontrivialSide (bagRight split.target) }
  · ext v
    exact ⟨fun hv => onlyRoot hv.1 hv.2, fun hv => by
      obtain rfl := Set.mem_singleton_iff.mp hv
      exact ⟨hxA, hxB⟩⟩
  · intro v w hv hw he
    rcases edgeCover he with h | h
    · exact hw.2 h.2
    · exact hv.2 h.1

/-- An inner block contains at least two cut vertices. -/
def IsInnerBlock {G : SimpleGraph V} (D : BlockIncidence G) (i : D.Index) : Prop :=
  ∃ v w, v ≠ w ∧ v ∈ D.bag i ∧ w ∈ D.bag i ∧ InTwoBags D.bag v ∧ InTwoBags D.bag w

/-- A leaf block attached at the specified cut vertex. -/
def IsLeafAt {G : SimpleGraph V} (D : BlockIncidence G) (r : V) (i : D.Index) : Prop :=
  r ∈ D.bag i ∧ ¬ D.IsInnerBlock i

theorem IsLeafAt.not_cut_other {G : SimpleGraph V} {D : BlockIncidence G}
    {r v : V} {i : D.Index} (hi : D.IsLeafAt r i) (hr : InTwoBags D.bag r)
    (hv : v ∈ D.bag i) (hne : v ≠ r) : ¬ InTwoBags D.bag v :=
  fun hc => hi.2 ⟨r, v, hne.symm, hi.1, hv, hr, hc⟩

theorem IsLeafAt.unique_bag_other {G : SimpleGraph V} {D : BlockIncidence G}
    {r v : V} {i j : D.Index} (hi : D.IsLeafAt r i) (hr : InTwoBags D.bag r)
    (hv : v ∈ D.bag i) (hne : v ≠ r) (hvj : v ∈ D.bag j) : j = i := by
  by_contra hij
  exact hi.not_cut_other hr hv hne ⟨j, i, hij, hvj, hv⟩

/-- The union of the leaf blocks at a cut vertex, with the root included even
when there are no such blocks. -/
def flower {G : SimpleGraph V} (D : BlockIncidence G) (r : V) : Set V :=
  insert r {v | ∃ i, D.IsLeafAt r i ∧ v ∈ D.bag i}

/-- The graph left after removing the nonroot vertices of the flower. -/
def flowerOutside {G : SimpleGraph V} (D : BlockIncidence G) (r : V) : Set V :=
  insert r (D.flower r)ᶜ

/-- The induced flower and its complement, joined at the cut vertex. -/
structure FlowerSeparation {G : SimpleGraph V} (D : BlockIncidence G) (r : V) where
  onePoint : OnePoint (D.flowerOutside r) (D.flower r) V
  root : onePoint.left onePoint.a = r
  flowerRoot : onePoint.b.val = r
  graph_eq : G = onePoint.graph (G.induce (D.flowerOutside r)) (G.induce (D.flower r))
  outside_connected : (G.induce (D.flowerOutside r)).Connected
  flower_connected : (G.induce (D.flower r)).Connected
  outside_nontrivial : Nontrivial (D.flowerOutside r)
  flower_nontrivial : Nontrivial (D.flower r)
  delete_flower_other : ∀ v : D.flower r, v ≠ onePoint.b →
    ((G.induce (D.flower r)).induce ({v}ᶜ : Set (D.flower r))).Connected

/-- A cut incident to both an inner block and a leaf block splits off its full
flower. Every nonroot vertex in the removed piece has connected deletion. -/
def flowerSeparation [Finite V] {G : SimpleGraph V} (D : BlockIncidence G) (hG : G.Connected)
    {r : V} (hr : InTwoBags D.bag r)
    (hinner : ∃ i, r ∈ D.bag i ∧ D.IsInnerBlock i) (hleaf : ∃ i, D.IsLeafAt r i) :
    D.FlowerSeparation r := by
  classical
  let A := D.flowerOutside r
  let B := D.flower r
  have hrA : r ∈ A := Set.mem_insert _ _
  have hrB : r ∈ B := Set.mem_insert _ _
  have covers (v : V) : v ∈ A ∨ v ∈ B := by
    by_cases hv : v ∈ B
    · exact Or.inr hv
    · exact Or.inl (Set.mem_insert_of_mem _ hv)
  have onlyRoot {v : V} (hvA : v ∈ A) (hvB : v ∈ B) : v = r :=
    (Set.mem_insert_iff.mp hvA).resolve_right (not_not_intro hvB)
  have adjB {v w : V} (hv : v ∈ B) (hne : v ≠ r) (h : G.Adj v w) : w ∈ B := by
    obtain ⟨i, hi, hv⟩ := (Set.mem_insert_iff.mp hv).resolve_left hne
    obtain ⟨j, hvj, hwj⟩ := D.cover_edge h
    have hji := hi.unique_bag_other hr hv hne hvj
    exact Set.mem_insert_of_mem _ ⟨i, hi, hji ▸ hwj⟩
  have edgeCover {v w : V} (h : G.Adj v w) :
      (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B) := by
    by_cases hv : v ∈ A
    · by_cases hw : w ∈ A
      · exact Or.inl ⟨hv, hw⟩
      · have hwB := (covers w).resolve_left hw
        exact Or.inr ⟨adjB hwB (fun he => hw (he.symm ▸ hrA)) h.symm, hwB⟩
    · have hvB := (covers v).resolve_left hv
      exact Or.inr ⟨hvB, adjB hvB (fun he => hv (he.symm ▸ hrA)) h⟩
  let seam := inducedOnePoint hrA hrB covers (fun {_} => onlyRoot)
  have hgraph : G = seam.graph (G.induce A) (G.induce B) :=
    inducedOnePoint_graph hrA hrB covers (fun {_} => onlyRoot) (fun {_ _} => edgeCover)
  have hfull := (seam.graph (G.induce A) (G.induce B)).induceUnivIso.connected_iff.mpr
    (hgraph ▸ hG)
  have hA := seam.connected_left (G.induce A) (G.induce B) hfull ⟨seam.a, Set.mem_univ _⟩
  have hB := seam.connected_right (G.induce A) (G.induce B) hfull ⟨seam.b, Set.mem_univ _⟩
  rw [Set.preimage_univ] at hA hB
  have hAc := (G.induce A).induceUnivIso.connected_iff.mp hA
  have hBc := (G.induce B).induceUnivIso.connected_iff.mp hB
  have nontrivial_of_bag {S : Set V} {i : D.Index} (hsub : D.bag i ⊆ S) : Nontrivial S := by
    let := nontrivial_of_two_le (D.block i).card
    exact (Set.inclusion_injective hsub).nontrivial
  have hAnt : Nontrivial A := by
    obtain ⟨i, _, hi⟩ := hinner
    apply nontrivial_of_bag (i := i)
    intro v hv
    by_cases he : v = r
    · exact he.symm ▸ hrA
    · apply Set.mem_insert_of_mem
      intro hvB
      obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hvB).resolve_left he
      exact hj.2 ((hj.unique_bag_other hr hvj he hv) ▸ hi)
  have hBnt : Nontrivial B := by
    obtain ⟨i, hi⟩ := hleaf
    exact nontrivial_of_bag (i := i) (fun _ hv => Set.mem_insert_of_mem _ ⟨i, hi, hv⟩)
  refine ⟨seam, rfl, rfl, hgraph, hAc, hBc, hAnt, hBnt, ?_⟩
  let := hAnt
  let := hBnt
  intro v hv
  have hv' : v.val ≠ r := fun he => hv (Subtype.ext he)
  obtain ⟨i, hi, hvi⟩ := (Set.mem_insert_iff.mp v.property).resolve_left hv'
  have hnot := mt (D.cut_iff v.val).mp (hi.not_cut_other hr hvi hv')
  have hcut := seam.swap.cut_left_iff (G.induce B) (G.induce A) hAc v
  rw [seam.swap_graph, ← hgraph] at hcut
  exact not_not.mp (fun hd => hnot (hcut.mpr (Or.inl hd)))

private def flowerUnion {G : SimpleGraph V} (D : BlockIncidence G) (r : V)
    (I : Finset {i // D.IsLeafAt r i}) : Set V :=
  insert r {v | ∃ i ∈ I, v ∈ D.bag i.val}

private theorem flowerUnion_counts [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r)
    (I : Finset {i // D.IsLeafAt r i}) :
    let F := D.flowerUnion r I
    let root : F := ⟨r, Set.mem_insert _ _⟩
    Nat.card F = (∑ i ∈ I, (Nat.card (D.bag i.val) - 1)) + 1 ∧
      rootedCount (G.induce F) root =
        ∏ i ∈ I, rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩ ∧
      connectedSetsCard (G.induce F) (fun S => root ∉ S) =
        ∑ i ∈ I, connectedSetsCard (G.induce (D.bag i.val)) (fun S => ⟨r, i.property.1⟩ ∉ S) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    let F := D.flowerUnion r ∅
    let root : F := ⟨r, Set.mem_insert _ _⟩
    have hsub : Subsingleton F := by
      refine ⟨fun v w => Subtype.ext ?_⟩
      have hv : v.val = r := by simpa [F, flowerUnion] using v.property
      have hw : w.val = r := by simpa [F, flowerUnion] using w.property
      exact hv.trans hw.symm
    let := hsub
    let : Nonempty F := ⟨root⟩
    change Nat.card F = _ ∧ rootedCount (G.induce F) root = _ ∧
      connectedSetsCard (G.induce F) (fun S => root ∉ S) = _
    rw [Finset.sum_empty, Finset.prod_empty, Finset.sum_empty, zero_add]
    refine ⟨Nat.card_unique, ?_, ?_⟩
    · unfold rootedCount connectedSetsCard
      have hsets : Unique (UnicyclicMinimization.ConnectedSets (G.induce F)
          (fun S => root ∈ S)) := by
        refine ⟨⟨⟨Set.univ, ?_, Set.mem_univ _⟩⟩, ?_⟩
        · exact ⟨fun x y => (Subsingleton.elim x y) ▸ Reachable.rfl⟩
        · intro S
          apply Subtype.ext
          exact Set.eq_univ_of_forall fun v => (Subsingleton.elim root v) ▸ S.property.2
      let := hsets
      exact Nat.card_unique
    · unfold connectedSetsCard
      apply Nat.card_eq_zero.mpr
      refine Or.inl ⟨fun ⟨S, hconn, hroot⟩ => ?_⟩
      obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
      exact hroot ((Subsingleton.elim v root) ▸ hv)
  | @insert i I hi ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    let A := D.flowerUnion r I
    let B := D.bag i.val
    let X := D.flowerUnion r (insert i I)
    have hA : A ⊆ X := by
      intro v hv
      rcases Set.mem_insert_iff.mp hv with he | ⟨j, hj, hvj⟩
      · exact he.symm ▸ Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨j, Finset.mem_insert_of_mem hj, hvj⟩
    have hB : B ⊆ X := fun _ h => Set.mem_insert_of_mem _ ⟨i, Finset.mem_insert_self _ _, h⟩
    have cover (v : X) : v.val ∈ A ∨ v.val ∈ B := by
      rcases Set.mem_insert_iff.mp v.property with he | ⟨j, hj, hvj⟩
      · exact Or.inl (he.symm ▸ Set.mem_insert _ _)
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inr hvj
        · exact Or.inl (Set.mem_insert_of_mem _ ⟨j, hj, hvj⟩)
    have onlyRoot {v : V} (hvA : v ∈ A) (hvB : v ∈ B) : v = r := by
      by_contra hne
      obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hvA).resolve_left hne
      have hji := i.property.unique_bag_other hr hvB hne hvj
      exact hi (Subtype.ext hji ▸ hj)
    let seam : OnePoint A B X :=
      { left := ⟨Set.inclusion hA, Set.inclusion_injective hA⟩
        right := ⟨Set.inclusion hB, Set.inclusion_injective hB⟩
        a := ⟨r, Set.mem_insert _ _⟩
        b := ⟨r, i.property.1⟩
        identify := by
          intro a b
          constructor
          · intro he
            have he' := congrArg Subtype.val he
            have ha := onlyRoot a.property (he'.symm ▸ b.property)
            exact ⟨Subtype.ext ha, Subtype.ext (he'.symm.trans ha)⟩
          · rintro ⟨rfl, rfl⟩
            rfl
        cover := fun v => (cover v).imp (fun hv => ⟨⟨v.val, hv⟩, rfl⟩)
          (fun hv => ⟨⟨v.val, hv⟩, rfl⟩) }
    have adjB {v w : X} (hv : v.val ∈ B) (hne : v.val ≠ r) (hadj : G.Adj v.val w.val) :
        w.val ∈ B := by
      obtain ⟨j, hvj, hwj⟩ := D.cover_edge hadj
      change w.val ∈ D.bag i.val
      exact (i.property.unique_bag_other hr hv hne hvj) ▸ hwj
    have hgraph : G.induce X = seam.graph (G.induce A) (G.induce B) := by
      ext v w
      change G.Adj v.val w.val ↔ ((G.induce A).map seam.left).Adj v w ∨
        ((G.induce B).map seam.right).Adj v w
      rw [map_adj, map_adj]
      constructor
      · intro h
        by_cases hv : v.val ∈ A
        · by_cases hw : w.val ∈ A
          · exact Or.inl ⟨⟨v.val, hv⟩, ⟨w.val, hw⟩, h, rfl, rfl⟩
          · have hwB := (cover w).resolve_left hw
            have hne : w.val ≠ r := fun he => hw (he.symm ▸ Set.mem_insert _ _)
            exact Or.inr ⟨⟨v.val, adjB hwB hne h.symm⟩, ⟨w.val, hwB⟩, h, rfl, rfl⟩
        · have hvB := (cover v).resolve_left hv
          have hne : v.val ≠ r := fun he => hv (he.symm ▸ Set.mem_insert _ _)
          exact Or.inr ⟨⟨v.val, hvB⟩, ⟨w.val, adjB hvB hne h⟩, h, rfl, rfl⟩
      · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
        · exact hab
        · exact hab
    have hc := onePoint_card seam
    have hsize : 2 ≤ Nat.card B := (D.block i.val).card
    have hmass := ih.1
    change Nat.card A = _ at hmass
    change _ + 1 = Nat.card A + Nat.card B at hc
    have hroot := seam.rootedCount_root (G.induce A) (G.induce B)
    have htotal := seam.connectedSetCount_graph (G.induce A) (G.induce B)
    rw [← hgraph] at hroot htotal
    change Nat.card X = _ ∧ rootedCount (G.induce X) (seam.left seam.a) = _ ∧
      connectedSetsCard (G.induce X) (fun S => seam.left seam.a ∉ S) = _
    refine ⟨?_, ?_, ?_⟩
    · change Nat.card X = (Nat.card B - 1) +
        (∑ k ∈ I, (Nat.card (D.bag k.val) - 1)) + 1
      rw [hmass] at hc
      omega
    · rw [hroot]
      exact (congrArg (· * _) ih.2.1).trans (Nat.mul_comm _ _)
    · rw [UnicyclicMinimization.connectedSetCount_eq,
        UnicyclicMinimization.connectedSetsCard_partition _ _ (fun S => seam.left seam.a ∈ S)]
        at htotal
      have h₁ := UnicyclicMinimization.connectedSetsCard_congr (G := G.induce X)
        (P := fun S => True ∧ seam.left seam.a ∈ S) (Q := fun S => seam.left seam.a ∈ S)
        (fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩)
      have h₂ := UnicyclicMinimization.connectedSetsCard_congr (G := G.induce X)
        (P := fun S => True ∧ seam.left seam.a ∉ S) (Q := fun S => seam.left seam.a ∉ S)
        (fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩)
      rw [h₁, h₂, ← rootedCount, hroot] at htotal
      change _ + connectedSetsCard (G.induce X) _ =
        _ + connectedSetsCard (G.induce A) _ + connectedSetsCard (G.induce B) _ at htotal
      have havoid := Nat.add_left_cancel (htotal.trans (Nat.add_assoc _ _ _))
      rw [havoid]
      exact (congrArg (· + _) ih.2.2).trans (Nat.add_comm _ _)

/-- The mass, rooted count and root-avoiding count of the actual induced flower
are the sum of masses, product of rooted counts and sum of avoiding counts
of its incident leaf blocks. -/
theorem flower_counts [Finite V] {G : SimpleGraph V} (D : BlockIncidence G) {r : V}
    (hr : InTwoBags D.bag r) [Fintype {i // D.IsLeafAt r i}] :
    let root : D.flower r := ⟨r, Set.mem_insert _ _⟩
    Nat.card (D.flower r) =
        (∑ i : {i // D.IsLeafAt r i}, (Nat.card (D.bag i.val) - 1)) + 1 ∧
      rootedCount (G.induce (D.flower r)) root =
        ∏ i : {i // D.IsLeafAt r i}, rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩ ∧
      connectedSetsCard (G.induce (D.flower r)) (fun S => root ∉ S) =
        ∑ i : {i // D.IsLeafAt r i},
          connectedSetsCard (G.induce (D.bag i.val)) (fun S => ⟨r, i.property.1⟩ ∉ S) := by
  classical
  have he : D.flowerUnion r Finset.univ = D.flower r := by
    apply congrArg (insert r)
    ext v
    exact ⟨fun ⟨i, _, hv⟩ => ⟨i.val, i.property, hv⟩,
      fun ⟨i, hi, hv⟩ => ⟨⟨i, hi⟩, Finset.mem_univ _, hv⟩⟩
  have counts (S : Set V) (hS : r ∈ S) (heS : D.flowerUnion r Finset.univ = S) :
      let root : S := ⟨r, hS⟩
      Nat.card S =
          (∑ i : {i // D.IsLeafAt r i}, (Nat.card (D.bag i.val) - 1)) + 1 ∧
        rootedCount (G.induce S) root =
          ∏ i : {i // D.IsLeafAt r i},
            rootedCount (G.induce (D.bag i.val)) ⟨r, i.property.1⟩ ∧
        connectedSetsCard (G.induce S) (fun T => root ∉ T) =
          ∑ i : {i // D.IsLeafAt r i},
            connectedSetsCard (G.induce (D.bag i.val)) (fun T => ⟨r, i.property.1⟩ ∉ T) := by
    subst S
    exact D.flowerUnion_counts hr Finset.univ
  exact counts _ _ he

/-- The core consists of the cut vertices and the inner blocks. -/
def coreNodes {G : SimpleGraph V} (D : BlockIncidence G) : Set (V ⊕ D.Index)
  | .inl v => InTwoBags D.bag v
  | .inr i => D.IsInnerBlock i

private def cutAndBlockNodes {G : SimpleGraph V} (D : BlockIncidence G) : Set (V ⊕ D.Index)
  | .inl v => InTwoBags D.bag v
  | .inr _ => True

/-- Removing the noncut vertices and then the blocks with at most one cut
preserves the tree on the remaining nodes, provided there is a cut vertex. -/
theorem core_isTree {G : SimpleGraph V} (D : BlockIncidence G) {x : V}
    (hx : InTwoBags D.bag x) : ((incidenceGraph D.bag).induce D.coreNodes).IsTree := by
  classical
  let T := incidenceGraph D.bag
  let S := D.cutAndBlockNodes
  let K : Set S := Subtype.val ⁻¹' D.coreNodes
  have hS : (T.induce S).Preconnected := by
    apply D.isTree.connected.preconnected.induce_of_degree_eq_one
    rintro (v | i) hv
    · rintro (w | j) hw (z | k) hz
      · exact hw.elim
      · exact hw.elim
      · exact hz.elim
      · apply congrArg Sum.inr
        by_contra hne
        exact hv ⟨j, k, hne, hw, hz⟩
    · exact (hv trivial).elim
  have hK : ((T.induce S).induce K).Preconnected := by
    apply hS.induce_of_degree_eq_one
    rintro ⟨v | i, hv⟩ hn
    · exact (hn hv).elim
    · rintro ⟨v | j, hv⟩ hvAdj ⟨w | k, hw⟩ hwAdj
      · apply Subtype.ext
        apply congrArg Sum.inl
        by_contra hne
        exact hn ⟨v, w, hne, hvAdj, hwAdj, hv, hw⟩
      · exact hwAdj.elim
      · exact hvAdj.elim
      · exact hvAdj.elim
  have hsub : D.coreNodes ⊆ S := by
    rintro (v | i) h
    · exact h
    · trivial
  let e : (T.induce S).induce K ≃g T.induce D.coreNodes :=
    { toEquiv := Equiv.subtypeSubtypeEquivSubtype (fun {_} h => hsub h)
      map_rel_iff' := by
        intro a b
        rfl }
  let : Nonempty K := ⟨⟨⟨.inl x, hx⟩, hx⟩⟩
  have hconn : ((T.induce S).induce K).Connected := ⟨hK⟩
  exact ⟨e.connected_iff.mp hconn, D.isTree.isAcyclic.induce _⟩

end BlockIncidence

end D5.S3.Combinatorics.Graph
