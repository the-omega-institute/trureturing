/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/CographHierarchyCode
   generality: I
   mirror-B: none(waiver:covered-by-laplacian-cospectrality-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unordered cotree codes and cograph isomorphism classes. -/

import D5.S3.Combinatorics.UnorderedTrees.ParentTree
import D5.S3.Combinatorics.SpectralGraph.Cographs.CographCotreeSwap

/-! The unordered hierarchy of a normalized cograph cotree. -/

namespace D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree

open SimpleGraph
open D5.S3.Combinatorics.UnorderedTrees ParentTree
open D5.S1.FixedPoints.RootedTransientTreeClassification
open D5.S1.FixedPoints.TransientTrees.RootedVertexReconstruction
open D5.S1.FixedPoints.TransientTrees.RootedVertexClassification

noncomputable section

attribute [local instance] Classical.propDecidable

private def graftParent {I : Type} {X : I → Type} (trees : ∀ i, ParentTree.Tree (X i)) :
    Option (Σ i, X i) → Option (Σ i, X i)
  | none => none
  | some ⟨i, x⟩ => if x = (trees i).root then none else some ⟨i, (trees i).parent x⟩

private def graft {I : Type} {X : I → Type} (trees : ∀ i, ParentTree.Tree (X i)) :
    ParentTree.Tree (Option (Σ i, X i)) where
  parent := graftParent trees
  root := none
  fixed_root := rfl
  reaches := by
    intro x
    rcases x with _ | ⟨i, x⟩
    · exact ⟨0, rfl⟩
    · induction x using (measure (depth (trees i))).wf.induction with
      | h x ih =>
        by_cases hx : x = (trees i).root
        · exact ⟨1, by simp [graftParent, hx]⟩
        · have hlt : depth (trees i) ((trees i).parent x) < depth (trees i) x := by
            rw [depth_parent (trees i) hx]
            omega
          obtain ⟨k, hk⟩ := ih _ hlt
          exact ⟨k + 1, by simpa [Function.iterate_succ_apply, graftParent, hx] using hk⟩

private theorem graft_child {I : Type} {X : I → Type} (trees : ∀ i, ParentTree.Tree (X i))
    (i : I) (x y : X i) :
    TransientChild (graft trees).parent (some ⟨i, x⟩) (some ⟨i, y⟩) ↔
      TransientChild (trees i).parent x y := by
  rw [transient_iff_child, transient_iff_child]
  by_cases hx : x = (trees i).root <;> simp [Child, graft, graftParent, hx]

private def graftChildEquiv {I : Type} {X : I → Type} (trees : ∀ i, ParentTree.Tree (X i))
    (i : I) (y : X i) :
    {x // TransientChild (trees i).parent x y} ≃
      {v // TransientChild (graft trees).parent v (some ⟨i, y⟩)} :=
  Equiv.ofBijective (fun x => ⟨some ⟨i, x.val⟩, (graft_child trees i x.val y).mpr x.property⟩)
    ⟨fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h), by
      rintro ⟨_ | ⟨j, x⟩, h⟩
      · have h' := (transient_iff_child _ _ _).mp h
        exact (h'.1 rfl).elim
      · have h' := h.2
        change graftParent trees (some ⟨j, x⟩) = some ⟨i, y⟩ at h'
        simp only [graftParent] at h'
        split at h'
        · contradiction
        · have hji : j = i := congrArg Sigma.fst (Option.some.inj h')
          subst j
          exact ⟨⟨x, (graft_child trees i x y).mp h⟩, rfl⟩⟩

private def graftRootChildEquiv {I : Type} {X : I → Type} (trees : ∀ i, ParentTree.Tree (X i)) :
    I ≃ {v // TransientChild (graft trees).parent v (graft trees).root} :=
  Equiv.ofBijective (fun i => ⟨some ⟨i, (trees i).root⟩,
      (transient_iff_child _ _ _).mpr ⟨by simp [graft], by simp [graft, graftParent]⟩⟩)
    ⟨fun _ _ h => congrArg Sigma.fst (Option.some.inj (congrArg Subtype.val h)), by
      rintro ⟨_ | ⟨i, x⟩, h⟩
      · exact (((transient_iff_child _ _ _).mp h).1 rfl).elim
      · have h' := h.2
        change graftParent trees (some ⟨i, x⟩) = none at h'
        simp only [graftParent] at h'
        split at h'
        · subst x
          exact ⟨i, rfl⟩
        · contradiction⟩

private theorem graft_branchCode {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]
    (trees : ∀ i, ParentTree.Tree (X i)) (i : I) (x : X i) :
    branchCode (graft trees).parent (some ⟨i, x⟩) = branchCode (trees i).parent x := by
  induction x using (transient_child_well_founded (trees i).parent).induction with
  | h x ih =>
    rw [branch_code_eq, branch_code_eq]
    apply congrArg Encodable.encode
    change Finset.univ.val.map (branchCode (graft trees).parent ∘ Subtype.val) =
      Finset.univ.val.map (branchCode (trees i).parent ∘ Subtype.val)
    conv_lhs => rw [← Multiset.map_univ_val_equiv (graftChildEquiv trees i x), Multiset.map_map]
    exact Multiset.map_congr rfl fun y _ => ih y.val y.property

private theorem graft_root_code {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]
    (trees : ∀ i, ParentTree.Tree (X i)) :
    branchCode (graft trees).parent (graft trees).root =
      Encodable.encode ((Finset.univ : Finset I).val.map
        (fun i => branchCode (trees i).parent (trees i).root)) := by
  rw [branch_code_eq]
  apply congrArg Encodable.encode
  change Finset.univ.val.map (branchCode (graft trees).parent ∘ Subtype.val) = _
  conv_lhs => rw [← Multiset.map_univ_val_equiv (graftRootChildEquiv trees), Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => graft_branchCode trees i (trees i).root

namespace Cotree

/-- The original hierarchy vertices, with separate summands for all cut components. -/
def HierarchyVertices {V : Type} {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) : Type :=
  t.rec (motive := fun {_} _ _ _ => Type) (fun _ _ => PUnit)
    (fun {_} {G} join _ _ _ _ X => Option (Σ C : (cutGraph G join).ConnectedComponent, X C))

/-- The canonical hierarchy retains each node and its parent edge, forgetting the operations. -/
def hierarchy {V : Type} {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) : ParentTree.Tree t.HierarchyVertices :=
  t.rec (motive := fun {_} _ _ t => ParentTree.Tree t.HierarchyVertices)
    (fun _ _ => (⟨id, PUnit.unit, rfl, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩ :
      ParentTree.Tree PUnit))
    (fun _ _ _ _ _ trees => graft trees)

@[instance_reducible]
private def hierarchyFintype {V : Type} [Finite V] {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) : Fintype t.HierarchyVertices :=
  t.rec (motive := fun {V} _ _ t => Finite V → Fintype t.HierarchyVertices)
    (fun _ _ _ => inferInstanceAs (Fintype PUnit))
    (fun {_} {G} join _ _ _ child ih finiteV => by
      letI := finiteV
      letI := Fintype.ofFinite (cutGraph G join).ConnectedComponent
      letI (C : (cutGraph G join).ConnectedComponent) : Fintype (child C).HierarchyVertices :=
        ih C inferInstance
      exact inferInstanceAs (Fintype (Option (Σ C, (child C).HierarchyVertices)))) inferInstance

/-- The existing rooted-tree branch code of the entire hierarchy. -/
def hierarchyCode {V : Type} [Finite V] {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) : ℕ :=
  letI := hierarchyFintype t
  branchCode t.hierarchy.parent t.hierarchy.root

theorem hierarchy_code_leaf {V : Type} [Finite V] {G : SimpleGraph V}
    (v : V) (unique : ∀ w, w = v) :
    (Cotree.leaf (G := G) v unique).hierarchyCode = Encodable.encode (0 : Multiset ℕ) := by
  unfold hierarchyCode
  let := hierarchyFintype (Cotree.leaf (G := G) v unique)
  rw [branch_code_eq]
  apply congrArg Encodable.encode
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨c, _, _⟩ := Multiset.mem_map.mp hn
  exact ((transient_iff_child _ _ _).mp c.property).1 (Subsingleton.elim (α := PUnit) _ _)

theorem hierarchy_code_node {V : Type} [Finite V] {G : SimpleGraph V}
    (join : Bool) (arity : Nontrivial (cutGraph G join).ConnectedComponent)
    (kind : (cutGraph G join).ConnectedComponent → Option Bool)
    (alternates : ∀ C, kind C ≠ some join)
    (child : ∀ C, Cotree (G.induce C.supp) (kind C)) :
    (Cotree.node join arity kind alternates child).hierarchyCode =
      Encodable.encode ((@Finset.univ _ (Fintype.ofFinite _)).val.map
        (fun C => (child C).hierarchyCode)) := by
  let := Fintype.ofFinite (cutGraph G join).ConnectedComponent
  let (C : (cutGraph G join).ConnectedComponent) := hierarchyFintype (child C)
  have h := graft_root_code (fun C => (child C).hierarchy)
  unfold hierarchyCode
  exact h

private abbrev flipJoin (flip join : Bool) : Bool := if flip then !join else join

private theorem cutGraph_cut {V : Type} (G : SimpleGraph V) (flip join : Bool) :
    cutGraph (cutGraph G flip) (flipJoin flip join) = cutGraph G join := by
  cases flip <;> cases join <;> simp [cutGraph]

private theorem cutGraph_induce {V : Type} (G : SimpleGraph V) (flip : Bool) (s : Set V) :
    cutGraph (G.induce s) flip = (cutGraph G flip).induce s := by
  cases flip
  · rfl
  · exact compl_induce_eq_induce_compl s

theorem not_connected_of_components {V : Type} (G : SimpleGraph V)
    (arity : Nontrivial G.ConnectedComponent) : ¬G.Connected := by
  intro h
  obtain ⟨C, D, hCD⟩ := arity.exists_pair_ne
  obtain ⟨u, hu⟩ := C.nonempty_supp
  obtain ⟨v, hv⟩ := D.nonempty_supp
  exact hCD (hu.symm.trans ((ConnectedComponent.eq.mpr (h.preconnected u v)).trans hv))

theorem rootKind_cutGraph {V : Type} {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) (flip : Bool) :
    rootKind (cutGraph G flip) = kind.map (flipJoin flip) := by
  cases t with
  | leaf v hv =>
    have hs : Subsingleton V := ⟨fun x y => (hv x).trans (hv y).symm⟩
    simp [rootKind, hs]
  | node join arity kind alternates child =>
    let H := cutGraph G flip
    have hcut : ¬ (cutGraph H (flipJoin flip join)).Connected := by
      rw [cutGraph_cut]
      exact not_connected_of_components _ arity
    have hs : ¬ Subsingleton V := not_subsingleton_iff_nontrivial.mpr
      ((Cotree.node join arity kind alternates child).nontrivial_iff.mpr (by simp))
    obtain ⟨C, _, _⟩ := arity.exists_pair_ne
    obtain ⟨v, _⟩ := C.nonempty_supp
    let : Nonempty V := ⟨v⟩
    change rootKind H = some (flipJoin flip join)
    cases hjoin : flipJoin flip join
    · have hd : ¬H.Connected := by simpa [hjoin, cutGraph] using hcut
      simp [rootKind, hs, hd]
    · have hd : ¬Hᶜ.Connected := by simpa [hjoin, cutGraph] using hcut
      have hc := H.connected_or_connected_compl.resolve_right hd
      simp [rootKind, hs, hc]

theorem rootKind_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : rootKind G = rootKind H := by
  have hs : Subsingleton V ↔ Subsingleton W :=
    ⟨fun h => e.toEquiv.surjective.subsingleton, fun h => e.toEquiv.injective.subsingleton⟩
  simp only [rootKind, hs, e.connected_iff]

private def matchedCutIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {flip : Bool} (e : cutGraph G flip ≃g H) (join : Bool) :
    cutGraph G join ≃g cutGraph H (flipJoin flip join) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change (cutGraph H (flipJoin flip join)).Adj (e u) (e v) ↔ (cutGraph G join).Adj u v
    have h := (cutGraphIso e (flipJoin flip join)).map_adj_iff (v := u) (w := v)
    have happly (x : V) : (cutGraphIso e (flipJoin flip join)) x = e x := by
      generalize flipJoin flip join = b
      cases b <;> rfl
    simpa only [happly, cutGraph_cut] using h

private def matchedChildIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {flip : Bool} (e : cutGraph G flip ≃g H) (join : Bool)
    (C : (cutGraph G join).ConnectedComponent) :
    cutGraph (G.induce C.supp) flip ≃g
      H.induce ((matchedCutIso e join).connectedComponentEquiv C).supp := by
  rw [cutGraph_induce]
  exact ⟨ConnectedComponent.isoEquivSupp (matchedCutIso e join) C, e.map_adj_iff⟩

/-- An isomorphism, with an optional complement on the source, preserves the unsigned hierarchy. -/
theorem hierarchy_code_eq_of_iso {V : Type} {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) (flip : Bool) :
    ∀ [Finite V] {W : Type} [Finite W] {H : SimpleGraph W} {kind' : Option Bool}
      (s : Cotree H kind'), (cutGraph G flip ≃g H) → t.hierarchyCode = s.hierarchyCode := by
  induction t with
  | @leaf V G v unique =>
    intro _ W _ H kind' s e
    have hk : kind' = none := by
      calc
        kind' = rootKind H := by
          have := (rootKind_cutGraph s false).symm
          cases kind' <;> exact this
        _ = rootKind (cutGraph G flip) := (rootKind_iso e).symm
        _ = none := rootKind_cutGraph (.leaf v unique) flip
    subst kind'
    cases s with
    | leaf w unique' => rw [hierarchy_code_leaf, hierarchy_code_leaf]
  | @node V G join arity kind alternates child ih =>
    intro _ W _ H kind' s e
    have hk : kind' = some (flipJoin flip join) := by
      calc
        kind' = rootKind H := by
          have := (rootKind_cutGraph s false).symm
          cases kind' <;> exact this
        _ = rootKind (cutGraph G flip) := (rootKind_iso e).symm
        _ = some (flipJoin flip join) := rootKind_cutGraph
          (.node join arity kind alternates child) flip
    subst kind'
    cases s with
    | node _ arity' kind' alternates' child' =>
      rw [hierarchy_code_node, hierarchy_code_node]
      apply congrArg Encodable.encode
      let ce := (matchedCutIso e join).connectedComponentEquiv
      let := Fintype.ofFinite (cutGraph G join).ConnectedComponent
      let := Fintype.ofFinite (cutGraph H (flipJoin flip join)).ConnectedComponent
      calc
        _ = Finset.univ.val.map (fun C => (child' (ce C)).hierarchyCode) :=
          Multiset.map_congr rfl fun C _ => ih C (child' (ce C)) (matchedChildIso e join C)
        _ = _ := by
          exact (Multiset.map_map _ _ _).symm.trans
            (congrArg (Multiset.map fun C => (child' C).hierarchyCode)
              (Multiset.map_univ_val_equiv ce))

private theorem node_code_ne_leaf {V : Type} [Finite V] {G : SimpleGraph V}
    (join : Bool) (arity : Nontrivial (cutGraph G join).ConnectedComponent)
    (kind : (cutGraph G join).ConnectedComponent → Option Bool)
    (alternates : ∀ C, kind C ≠ some join)
    (child : ∀ C, Cotree (G.induce C.supp) (kind C)) :
    (Cotree.node join arity kind alternates child).hierarchyCode ≠
      Encodable.encode (0 : Multiset ℕ) := by
  rw [hierarchy_code_node, ne_eq, Encodable.encode_inj]
  intro h
  let := Fintype.ofFinite (cutGraph G join).ConnectedComponent
  let := arity
  have hcard := congrArg Multiset.card h
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Multiset.card_zero] at hcard
  exact (Fintype.card_pos (α := (cutGraph G join).ConnectedComponent)).ne' hcard

private theorem matching_components {V W : Type} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {join join' : Bool} {arity : Nontrivial (cutGraph G join).ConnectedComponent}
    {arity' : Nontrivial (cutGraph H join').ConnectedComponent}
    {kind : (cutGraph G join).ConnectedComponent → Option Bool}
    {kind' : (cutGraph H join').ConnectedComponent → Option Bool}
    {alternates : ∀ C, kind C ≠ some join} {alternates' : ∀ D, kind' D ≠ some join'}
    {child : ∀ C, Cotree (G.induce C.supp) (kind C)}
    {child' : ∀ D, Cotree (H.induce D.supp) (kind' D)}
    (h : (Cotree.node join arity kind alternates child).hierarchyCode =
      (Cotree.node join' arity' kind' alternates' child').hierarchyCode) :
    ∃ ce : (cutGraph G join).ConnectedComponent ≃ (cutGraph H join').ConnectedComponent,
      ∀ C, (child C).hierarchyCode = (child' (ce C)).hierarchyCode := by
  let t := Cotree.node join arity kind alternates child
  let s := Cotree.node join' arity' kind' alternates' child'
  let := hierarchyFintype t
  let := hierarchyFintype s
  obtain ⟨e, he⟩ := matching_children (f := t.hierarchy.parent) (g := s.hierarchy.parent)
    (r := t.hierarchy.root) (s := s.hierarchy.root) h
  let left := graftRootChildEquiv (fun C => (child C).hierarchy)
  let right := graftRootChildEquiv (fun D => (child' D).hierarchy)
  let ce := left.trans (e.trans right.symm)
  refine ⟨ce, fun C => ?_⟩
  let := Fintype.ofFinite (cutGraph G join).ConnectedComponent
  let := Fintype.ofFinite (cutGraph H join').ConnectedComponent
  let (C : (cutGraph G join).ConnectedComponent) := hierarchyFintype (child C)
  let (D : (cutGraph H join').ConnectedComponent) := hierarchyFintype (child' D)
  have hleft := graft_branchCode (fun C => (child C).hierarchy) C (child C).hierarchy.root
  have hright := graft_branchCode (fun D => (child' D).hierarchy) (ce C)
    (child' (ce C)).hierarchy.root
  have same : right (ce C) = e (left C) := Equiv.apply_symm_apply right _
  exact hleft.symm.trans ((he (left C)).trans ((congrArg (branchCode s.hierarchy.parent ∘
    Subtype.val) same.symm).trans hright))

private def iso_of_matching_components {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (flip join : Bool)
    (ce : (cutGraph G join).ConnectedComponent ≃
      (cutGraph H (flipJoin flip join)).ConnectedComponent)
    (iso : ∀ C, cutGraph (G.induce C.supp) flip ≃g H.induce (ce C).supp) :
    cutGraph G flip ≃g H := by
  let L : (Σ C : (cutGraph G join).ConnectedComponent, C.supp) ≃ V :=
    Equiv.sigmaFiberEquiv (cutGraph G join).connectedComponentMk
  let R : (Σ D : (cutGraph H (flipJoin flip join)).ConnectedComponent, D.supp) ≃ W :=
    Equiv.sigmaFiberEquiv (cutGraph H (flipJoin flip join)).connectedComponentMk
  let E : (Σ C : (cutGraph G join).ConnectedComponent, C.supp) ≃
      (Σ D : (cutGraph H (flipJoin flip join)).ConnectedComponent, D.supp) :=
    Equiv.sigmaCongr ce (fun C => (iso C).toEquiv)
  refine ⟨L.symm.trans (E.trans R), ?_⟩
  intro u v
  obtain ⟨⟨C, x⟩, rfl⟩ := L.surjective u
  obtain ⟨⟨D, y⟩, rfl⟩ := L.surjective v
  have hE (C) (x : C.supp) : R (E ⟨C, x⟩) = (iso C x).val := rfl
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hE]
  change H.Adj (iso C x).val (iso D y).val ↔ (cutGraph G flip).Adj x.val y.val
  by_cases h : C = D
  · subst D
    have he := (iso C).map_adj_iff (v := x) (w := y)
    exact he.trans (Iff.of_eq (congrArg (fun K : SimpleGraph C.supp => K.Adj x y)
      (cutGraph_induce G flip C.supp)))
  · have hab : (cutGraph G join).connectedComponentMk x.val ≠
        (cutGraph G join).connectedComponentMk y.val := by
      intro heq
      apply h
      exact x.property.symm.trans (heq.trans y.property)
    have hab' : (cutGraph (cutGraph G flip) (flipJoin flip join)).connectedComponentMk x.val ≠
        (cutGraph (cutGraph G flip) (flipJoin flip join)).connectedComponentMk y.val := by
      rw [cutGraph_cut]
      exact hab
    have hCD : (cutGraph H (flipJoin flip join)).connectedComponentMk (iso C x).val ≠
        (cutGraph H (flipJoin flip join)).connectedComponentMk (iso D y).val :=
      fun eq => h (ce.injective ((iso C x).property.symm.trans (eq.trans (iso D y).property)))
    exact (adj_iff_join_of_component_ne _ hCD).trans (adj_iff_join_of_component_ne _ hab').symm

/-- Equal unsigned hierarchies reconstruct the graph once the relative root operations are fixed.
Singletons carry no root operation. -/
theorem iso_of_hierarchy_code_eq {V : Type} {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) (flip : Bool) :
    ∀ [Finite V] {W : Type} [Finite W] {H : SimpleGraph W} {kind' : Option Bool}
      (s : Cotree H kind'), t.hierarchyCode = s.hierarchyCode →
      (∀ j k, kind = some j → kind' = some k → k = flipJoin flip j) →
      Nonempty (cutGraph G flip ≃g H) := by
  induction t with
  | @leaf V G v unique =>
    intro _ W _ H kind' s h _
    cases s with
    | leaf w unique' =>
      refine ⟨⟨⟨fun _ => w, fun _ => v, fun x => (unique x).symm,
        fun y => (unique' y).symm⟩, ?_⟩⟩
      intro a b
      rw [unique a, unique b]
      simp
    | node join arity kind' alt child =>
      rw [hierarchy_code_leaf] at h
      exact (node_code_ne_leaf join arity kind' alt child h.symm).elim
  | @node V G join arity kind alt child ih =>
    intro _ W _ H kind' s h hkind
    cases s with
    | leaf w unique =>
      rw [hierarchy_code_leaf] at h
      exact (node_code_ne_leaf join arity kind alt child h).elim
    | node join' arity' kind' alt' child' =>
      have hj := hkind join join' rfl rfl
      subst join'
      obtain ⟨ce, hc⟩ := matching_components h
      have sub (C : (cutGraph G join).ConnectedComponent) :
          Nonempty (cutGraph (G.induce C.supp) flip ≃g H.induce (ce C).supp) := by
        apply ih C (child' (ce C)) (hc C)
        intro j k hj hk
        have hj' : j ≠ join := fun eq => alt C (hj.trans (congrArg some eq))
        have hk' : k ≠ flipJoin flip join := fun eq => alt' _ (hk.trans (congrArg some eq))
        cases flip <;> cases join <;> cases j <;> cases k <;>
          first | rfl | exact (hj' rfl).elim | exact (hk' rfl).elim
      exact ⟨iso_of_matching_components flip join ce (fun C => (sub C).some)⟩

/-- The underlying hierarchy of the full subtree at a specified original hierarchy vertex. -/
def subtreeCode {V : Type} [Finite V] {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) (x : t.HierarchyVertices) : ℕ :=
  letI := hierarchyFintype t
  branchCode t.hierarchy.parent x

/-- A hierarchy occurs when it is the full subtree rooted at some vertex. -/
def HierarchyOccurs {V : Type} [Finite V] {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) (pattern : ℕ) : Prop :=
  ∃ x : t.HierarchyVertices, t.subtreeCode x = pattern

theorem subtree_code_child {V : Type} [Finite V] {G : SimpleGraph V}
    {join : Bool} {arity : Nontrivial (cutGraph G join).ConnectedComponent}
    {kind : (cutGraph G join).ConnectedComponent → Option Bool}
    {alt : ∀ C, kind C ≠ some join} {child : ∀ C, Cotree (G.induce C.supp) (kind C)}
    (C : (cutGraph G join).ConnectedComponent) (x : (child C).HierarchyVertices) :
    (Cotree.node join arity kind alt child).subtreeCode (some ⟨C, x⟩) =
      (child C).subtreeCode x := by
  let := Fintype.ofFinite (cutGraph G join).ConnectedComponent
  let (C : (cutGraph G join).ConnectedComponent) := hierarchyFintype (child C)
  exact graft_branchCode (fun C => (child C).hierarchy) C x

private theorem hierarchy_occurs_of_signed_occurrence {P : Type} [Finite P]
    {A : SimpleGraph P} (a : Cotree A (some false)) {sign : Bool}
    {V : Type} {G : SimpleGraph V} {kind : Option Bool}
    {t : Cotree G kind} {e : P ↪ V} (h : Occurrence A sign t e) :
    ∀ [Finite V], t.HierarchyOccurs a.hierarchyCode := by
  induction h with
  | here s iso =>
    intro _
    exact ⟨s.hierarchy.root, (hierarchy_code_eq_of_iso a sign s iso).symm⟩
  | descend C _ ih =>
    intro _
    obtain ⟨x, hx⟩ := ih
    exact ⟨some ⟨C, x⟩, (subtree_code_child C x).trans hx⟩

private theorem signed_occurrence_of_hierarchy_occurs {P : Type} [Finite P]
    {A : SimpleGraph P} (a : Cotree A (some false))
    {V : Type} {G : SimpleGraph V} {kind : Option Bool} (t : Cotree G kind) :
    ∀ [Finite V], t.HierarchyOccurs a.hierarchyCode →
      ∃ (sign : Bool) (e : P ↪ V), Occurrence A sign t e := by
  induction t with
  | @leaf V G v unique =>
    intro _ h
    obtain ⟨x, hx⟩ := h
    have hx' : x = (Cotree.leaf (G := G) v unique).hierarchy.root :=
      Subsingleton.elim (α := PUnit) _ _
    subst x
    have hcode : (Cotree.leaf (G := G) v unique).hierarchyCode = a.hierarchyCode := hx
    rw [hierarchy_code_leaf] at hcode
    cases a
    exact (node_code_ne_leaf _ _ _ _ _ hcode.symm).elim
  | @node V G join arity kind alt child ih =>
    intro _ h
    obtain ⟨_ | ⟨C, x⟩, hx⟩ := h
    · let s := Cotree.node join arity kind alt child
      have hcode : s.hierarchyCode = a.hierarchyCode := hx
      obtain ⟨iso⟩ := iso_of_hierarchy_code_eq a join s hcode.symm (by
        intro j k hj hk
        cases Option.some.inj hj
        cases Option.some.inj hk
        cases join <;> rfl)
      exact ⟨join, iso.toEquiv.toEmbedding, .here s iso⟩
    · have hc := (subtree_code_child (arity := arity) (alt := alt) C x).symm.trans hx
      obtain ⟨sign, e, he⟩ := ih C ⟨x, hc⟩
      exact ⟨sign, _, .descend C he⟩

/-- A whole descendant subtree of the disconnected witness shape is exactly an occurrence
of the witness at a union node or of its complement at a join node. -/
theorem hierarchy_occurs_iff_signed_occurrence {P V : Type} [Finite P] [Finite V]
    {A : SimpleGraph P} (a : Cotree A (some false))
    {G : SimpleGraph V} {kind : Option Bool} (t : Cotree G kind) :
    t.HierarchyOccurs a.hierarchyCode ↔ ∃ (sign : Bool) (e : P ↪ V), Occurrence A sign t e :=
  ⟨signed_occurrence_of_hierarchy_occurs a t,
    fun ⟨_, _, h⟩ => hierarchy_occurs_of_signed_occurrence a h⟩

open Classical in
/-- A cograph containing the disconnected witness hierarchy has a nonisomorphic
Laplacian-cospectral cograph on the same carrier, with the same connectivity.
The switched induced graph is realized on the vertex range of the occurrence. -/
theorem exists_laplacian_mate_of_hierarchy_occurs {P V : Type} [Fintype P] [Nonempty P]
    [Fintype V] {A B : SimpleGraph P} (a : Cotree A (some false))
    (hB : B.IsP4Free) (hAd : ¬A.Connected) (hBd : ¬B.Connected)
    (hAB : ¬Nonempty (A ≃g B)) (hpoly : (A.lapMatrix ℤ).charpoly = (B.lapMatrix ℤ).charpoly)
    {G : SimpleGraph V} {kind : Option Bool} (t : Cotree G kind) (hG : G.IsP4Free)
    (ho : t.HierarchyOccurs a.hierarchyCode) :
    ∃ (K : SimpleGraph V) (sign : Bool) (e : P ↪ V),
      Occurrence A sign t e ∧ K.IsP4Free ∧ ¬Nonempty (G ≃g K) ∧
      (G.lapMatrix ℤ).charpoly = (K.lapMatrix ℤ).charpoly ∧
      (G.Connected ↔ K.Connected) ∧ (Gᶜ.Connected ↔ Kᶜ.Connected) ∧
      K.comap e = cutGraph B sign ∧
      (∀ u v, u ∉ Set.range e ∨ v ∉ Set.range e → (G.Adj u v ↔ K.Adj u v)) := by
  obtain ⟨sign, e, he⟩ := (hierarchy_occurs_iff_signed_occurrence a t).mp ho
  obtain ⟨K, hK, hni, hchar, hc, hcc, hrealize, hlocal⟩ :=
    exists_mate_of_occurrence hB hAd hBd hAB hpoly he hG
  exact ⟨K, sign, e, he, hK, hni, hchar, hc, hcc, hrealize, hlocal⟩

#print axioms hierarchy_code_eq_of_iso
#print axioms iso_of_hierarchy_code_eq
#print axioms hierarchy_occurs_iff_signed_occurrence
#print axioms exists_laplacian_mate_of_hierarchy_occurs

/-- Equal hierarchy codes transport the whole-subtree event through the original vertices. -/
theorem hierarchy_occurs_congr {V W : Type} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {kind kind' : Option Bool}
    (t : Cotree G kind) (s : Cotree H kind') (h : t.hierarchyCode = s.hierarchyCode)
    (pattern : ℕ) : t.HierarchyOccurs pattern ↔ s.HierarchyOccurs pattern := by
  let := hierarchyFintype t
  let := hierarchyFintype s
  let T := t.hierarchy
  let S := s.hierarchy
  obtain ⟨e⟩ := rooted_vertex_equiv_of_branch_code_eq T.parent S.parent T.root S.root h
  constructor
  · rintro ⟨x, hx⟩
    let x' : Descendant T.parent T.root := ⟨x, all_descendant T x⟩
    exact ⟨(e.equiv x').val, (descendant_branch_code_eq e x').symm.trans hx⟩
  · rintro ⟨y, hy⟩
    let y' : Descendant S.parent S.root := ⟨y, all_descendant S y⟩
    refine ⟨(e.equiv.symm y').val, (descendant_branch_code_eq e (e.equiv.symm y')).trans ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hy

end Cotree

/-- Graph isomorphism on the cographs of order `n`. -/
def cographSetoid (n : ℕ) : Setoid {G : SimpleGraph (Fin n) // G.IsP4Free} where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Unlabeled cographs, with one element per graph isomorphism class. -/
abbrev CographClass (n : ℕ) := Quotient (cographSetoid n)

def canonicalCotree {n : ℕ} [Nonempty (Fin n)]
    (G : {G : SimpleGraph (Fin n) // G.IsP4Free}) : Cotree G.val (rootKind G.val) :=
  (exists_cotree G.property.not_pathGraph_four_isIndContained).some

/-- The root operation and unsigned hierarchy determine an unlabeled nonempty cograph. -/
def classHierarchy {n : ℕ} [Nonempty (Fin n)] :
    CographClass n → Option Bool × ℕ :=
  Quotient.lift (fun G => (rootKind G.val, (canonicalCotree G).hierarchyCode)) (by
    rintro G H ⟨e⟩
    exact Prod.ext (Cotree.rootKind_iso e)
      (Cotree.hierarchy_code_eq_of_iso (canonicalCotree G) false (canonicalCotree H) e))

theorem classHierarchy_injective {n : ℕ} [Nonempty (Fin n)] :
    Function.Injective (classHierarchy (n := n)) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h G =>
    induction y using Quotient.inductionOn with
    | h H =>
      intro h
      change (rootKind G.val, (canonicalCotree G).hierarchyCode) =
        (rootKind H.val, (canonicalCotree H).hierarchyCode) at h
      apply Quotient.sound
      exact Cotree.iso_of_hierarchy_code_eq (canonicalCotree G) false (canonicalCotree H)
        (congrArg Prod.snd h) (by
          intro j k hj hk
          exact (Option.some.inj (hj.symm.trans ((congrArg Prod.fst h).trans hk))).symm)

/-- The fixed forbidden-subhierarchy event on the unlabeled population. -/
def classHierarchyOccurs {n : ℕ} [Nonempty (Fin n)] (pattern : ℕ) : CographClass n → Prop :=
  Quotient.lift (fun G => (canonicalCotree G).HierarchyOccurs pattern) (by
    rintro G H ⟨e⟩
    exact propext (Cotree.hierarchy_occurs_congr (canonicalCotree G) (canonicalCotree H)
      (Cotree.hierarchy_code_eq_of_iso (canonicalCotree G) false (canonicalCotree H) e) pattern))

/-- The integer Laplacian characteristic polynomial on unlabeled cographs. -/
def classLapCharpoly {n : ℕ} : CographClass n → Polynomial ℤ :=
  Quotient.lift (fun G => lapCharpoly G.val)
    (fun _ _ ⟨e⟩ => lap_charpoly_iso e)

/-- Connectivity on unlabeled cographs. -/
def classConnected {n : ℕ} : CographClass n → Prop :=
  Quotient.lift (fun G => G.val.Connected)
    (fun _ _ ⟨e⟩ => propext e.connected_iff)

open Classical in
/-- The whole-subhierarchy event produces a distinct class with the same
Laplacian polynomial and connectivity, inside the uniform unlabeled population. -/
theorem exists_class_mate_of_hierarchy_occurs {n : ℕ} [Nonempty (Fin n)]
    {P : Type} [Fintype P] [Nonempty P] {A B : SimpleGraph P} (a : Cotree A (some false))
    (hB : B.IsP4Free) (hAd : ¬A.Connected) (hBd : ¬B.Connected)
    (hAB : ¬Nonempty (A ≃g B)) (hpoly : (A.lapMatrix ℤ).charpoly = (B.lapMatrix ℤ).charpoly)
    (c : CographClass n) (ho : classHierarchyOccurs a.hierarchyCode c) :
    ∃ d : CographClass n, d ≠ c ∧ classLapCharpoly d = classLapCharpoly c ∧
      (classConnected d ↔ classConnected c) := by
  induction c using Quotient.inductionOn with
  | h G =>
    obtain ⟨K, _, _, _, hK, hni, hchar, hc, _⟩ :=
      Cotree.exists_laplacian_mate_of_hierarchy_occurs a hB hAd hBd hAB hpoly
        (canonicalCotree G) G.property ho
    let d : CographClass n := Quotient.mk _ ⟨K, hK⟩
    refine ⟨d, ?_, hchar.symm, hc.symm⟩
    intro eq
    obtain ⟨e⟩ : Nonempty (K ≃g G.val) := Quotient.exact eq
    exact hni ⟨e.symm⟩

/-- The positive leaf grading of unordered hierarchies without unary vertices.
The finite index set records child occurrences, including repeated codes. -/
inductive LeafGrading : ℕ → ℕ → Prop
  | leaf : LeafGrading (Encodable.encode (0 : Multiset ℕ)) 1
  | node {k : ℕ} (arity : 2 ≤ k) (code weight : Fin k → ℕ)
      (children : ∀ i, LeafGrading (code i) (weight i)) :
      LeafGrading (Encodable.encode (Finset.univ.val.map code)) (∑ i, weight i)

theorem LeafGrading.node_fintype {I : Type} [Fintype I]
    (arity : 2 ≤ Fintype.card I) (code weight : I → ℕ)
    (children : ∀ i, LeafGrading (code i) (weight i)) :
    LeafGrading (Encodable.encode (Finset.univ.val.map code)) (∑ i, weight i) := by
  let e := Fintype.equivFin I
  have h := LeafGrading.node arity (code ∘ e.symm) (weight ∘ e.symm)
    (fun i => children (e.symm i))
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv e.symm] at h
  exact (e.symm.sum_comp weight) ▸ h

theorem LeafGrading.positive {code n : ℕ} (h : LeafGrading code n) : 0 < n := by
  induction h with
  | leaf => exact Nat.one_pos
  | @node k arity code weight children ih =>
    let i : Fin k := ⟨0, by omega⟩
    exact (ih i).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (weight j))
      (Finset.mem_univ i))

namespace Cotree

/-- The unsigned hierarchy has exactly the order of its graph in the leaf grading. -/
theorem hierarchy_leafGrading {V : Type} {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) : ∀ [Finite V], LeafGrading t.hierarchyCode (Nat.card V) := by
  induction t with
  | @leaf V G v unique =>
    intro _
    letI : Unique V := ⟨⟨v⟩, unique⟩
    simpa [hierarchy_code_leaf, Nat.card_unique] using LeafGrading.leaf
  | @node V G join arity kind alt child ih =>
    intro _
    let I := (cutGraph G join).ConnectedComponent
    letI : Fintype I := Fintype.ofFinite _
    letI : Nontrivial I := arity
    letI : ∀ i : (cutGraph G join).ConnectedComponent,
        Fintype {x : V // (cutGraph G join).connectedComponentMk x = i} :=
      fun _ => Fintype.ofFinite _
    have hcard : Nat.card V = ∑ i : I, Nat.card i.supp := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (cutGraph G join).connectedComponentMk),
        Nat.card_eq_fintype_card, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun i _ => Nat.card_eq_fintype_card.symm
    rw [hierarchy_code_node, hcard]
    exact LeafGrading.node_fintype Fintype.one_lt_card (fun i => (child i).hierarchyCode)
      (fun i => Nat.card i.supp) (fun i => ih i)

end Cotree

end

end D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree
