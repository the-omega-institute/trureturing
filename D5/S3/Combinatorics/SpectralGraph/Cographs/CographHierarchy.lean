import D5.S3.Combinatorics.UnorderedTrees.ParentTree
import D5.S3.Combinatorics.SpectralGraph.Cographs.CographCotreeSwap
import D5.S3.Combinatorics.SpectralGraph.Cographs.CographLaplacianPair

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

private theorem hierarchy_code_leaf {V : Type} [Finite V] {G : SimpleGraph V}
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

private theorem hierarchy_code_node {V : Type} [Finite V] {G : SimpleGraph V}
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

private theorem not_connected_of_components {V : Type} (G : SimpleGraph V)
    (arity : Nontrivial G.ConnectedComponent) : ¬G.Connected := by
  intro h
  obtain ⟨C, D, hCD⟩ := arity.exists_pair_ne
  obtain ⟨u, hu⟩ := C.nonempty_supp
  obtain ⟨v, hv⟩ := D.nonempty_supp
  exact hCD (hu.symm.trans ((ConnectedComponent.eq.mpr (h.preconnected u v)).trans hv))

private theorem rootKind_cutGraph {V : Type} {G : SimpleGraph V} {kind : Option Bool}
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

private theorem rootKind_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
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

private theorem subtree_code_child {V : Type} [Finite V] {G : SimpleGraph V}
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

private def canonicalCotree {n : ℕ} [Nonempty (Fin n)]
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

private theorem LeafGrading.node_fintype {I : Type} [Fintype I]
    (arity : 2 ≤ Fintype.card I) (code weight : I → ℕ)
    (children : ∀ i, LeafGrading (code i) (weight i)) :
    LeafGrading (Encodable.encode (Finset.univ.val.map code)) (∑ i, weight i) := by
  let e := Fintype.equivFin I
  have h := LeafGrading.node arity (code ∘ e.symm) (weight ∘ e.symm)
    (fun i => children (e.symm i))
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv e.symm] at h
  exact (e.symm.sum_comp weight) ▸ h

private theorem LeafGrading.positive {code n : ℕ} (h : LeafGrading code n) : 0 < n := by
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

private def unionGraphs {I : Type} {X : I → Type} (G : ∀ i, SimpleGraph (X i)) :
    SimpleGraph (Σ i, X i) where
  Adj x y := ∃ h : y.1 = x.1, (G x.1).Adj x.2 (h ▸ y.2)
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨he, h⟩
    change j = i at he
    subst j
    exact ⟨rfl, h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨he, h⟩
    exact (G x.1).irrefl h⟩

private theorem p4Free_unionGraphs {I : Type} {X : I → Type}
    {G : ∀ i, SimpleGraph (X i)} (hp : ∀ i, (G i).IsP4Free) :
    (unionGraphs G).IsP4Free := by
  rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ ⟨l, d⟩ ⟨hji, hab⟩ ⟨hkj, hbc⟩ ⟨hlk, hcd⟩ hac had hbd
  change j = i at hji
  change k = j at hkj
  change l = k at hlk
  subst j k l
  exact hp i a b c d hab hbc hcd (fun h => hac ⟨rfl, h⟩)
    (fun h => had ⟨rfl, h⟩) (fun h => hbd ⟨rfl, h⟩)

private theorem unionGraphs_reachable_iff {I : Type} {X : I → Type}
    {G : ∀ i, SimpleGraph (X i)} (hc : ∀ i, (G i).Connected) (x y : Σ i, X i) :
    (unionGraphs G).Reachable x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons ha _ ih =>
      obtain ⟨e, _⟩ := ha
      exact e.symm.trans ih
  · obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    rintro (h : i = j)
    subst j
    exact (hc i).preconnected x y |>.map
      (⟨Sigma.mk i, fun ha => ⟨rfl, ha⟩⟩ : G i →g unionGraphs G)

private def unionComponentIndex {I : Type} {X : I → Type}
    {G : ∀ i, SimpleGraph (X i)} (hc : ∀ i, (G i).Connected) :
    (unionGraphs G).ConnectedComponent ≃ I := by
  let f : (unionGraphs G).ConnectedComponent → I :=
    Quot.lift Sigma.fst (fun x y h => (unionGraphs_reachable_iff hc x y).mp h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · exact ConnectedComponent.ind₂ (fun x y h =>
      ConnectedComponent.eq.mpr ((unionGraphs_reachable_iff hc x y).mpr h))
  · intro i
    obtain ⟨x⟩ := (hc i).nonempty
    exact ⟨(unionGraphs G).connectedComponentMk ⟨i, x⟩, rfl⟩

private theorem unionComponentIndex_mem {I : Type} {X : I → Type}
    {G : ∀ i, SimpleGraph (X i)} (hc : ∀ i, (G i).Connected)
    (C : (unionGraphs G).ConnectedComponent) (x : Σ i, X i) :
    x ∈ C.supp ↔ x.1 = unionComponentIndex hc C := by
  change (unionGraphs G).connectedComponentMk x = C ↔ _
  exact (unionComponentIndex hc).injective.eq_iff.symm

private def signedUnion {I : Type} {X : I → Type} (G : ∀ i, SimpleGraph (X i))
    (join : Bool) : SimpleGraph (Σ i, X i) :=
  cutGraph (unionGraphs (fun i => cutGraph (G i) join)) join

private theorem cut_signedUnion {I : Type} {X : I → Type} (G : ∀ i, SimpleGraph (X i))
    (join : Bool) :
    cutGraph (signedUnion G join) join = unionGraphs (fun i => cutGraph (G i) join) := by
  cases join <;> simp [signedUnion, cutGraph]

private theorem signedUnion_p4Free {I : Type} {X : I → Type}
    {G : ∀ i, SimpleGraph (X i)} (join : Bool) (hp : ∀ i, (G i).IsP4Free) :
    (signedUnion G join).IsP4Free := by
  cases join
  · exact p4Free_unionGraphs hp
  · exact (p4Free_unionGraphs fun i => (hp i).compl).compl

private def unionFiberIso {I : Type} {X : I → Type}
    (G : ∀ i, SimpleGraph (X i)) (join : Bool)
    (hc : ∀ i, (cutGraph (G i) join).Connected)
    (C : (unionGraphs (fun i => cutGraph (G i) join)).ConnectedComponent) :
    G (unionComponentIndex hc C) ≃g (signedUnion G join).induce C.supp := by
  let i := unionComponentIndex hc C
  let f : X i → C.supp :=
    fun x => ⟨⟨i, x⟩, (unionComponentIndex_mem hc C _).mpr rfl⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, ?_⟩
  · intro x y h
    simpa [f] using congrArg Subtype.val h
  · rintro ⟨⟨j, y⟩, hy⟩
    have e : j = i := (unionComponentIndex_mem hc C _).mp hy
    subst j
    exact ⟨y, rfl⟩
  · intro x y
    change (signedUnion G join).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (G i).Adj x y
    cases join
    · simp [signedUnion, cutGraph, unionGraphs]
    · simp [signedUnion, cutGraph, unionGraphs, SimpleGraph.compl_adj]
      exact ⟨fun ⟨hne, ha⟩ => ha hne, fun ha => ⟨ha.ne, fun _ => ha⟩⟩

private theorem cut_connected_of_kind {V : Type} {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) (join : Bool) (hk : kind ≠ some join) :
    (cutGraph G join).Connected := by
  cases t with
  | leaf v hv =>
    letI : Subsingleton V := ⟨fun x y => (hv x).trans (hv y).symm⟩
    exact { preconnected := fun x y => by rw [Subsingleton.elim y x]
            nonempty := ⟨v⟩ }
  | node sign arity kinds alt child =>
    letI : Nonempty V := by
      obtain ⟨C, _, _⟩ := arity.exists_pair_ne
      obtain ⟨v, _⟩ := C.nonempty_supp
      exact ⟨v⟩
    have hd := Cotree.not_connected_of_components _ arity
    cases sign <;> cases join
    · exact (hk rfl).elim
    · exact G.connected_or_connected_compl.resolve_left hd
    · exact G.connected_or_connected_compl.resolve_right hd
    · exact (hk rfl).elim

private theorem rootKind_of_cotree {V : Type} {G : SimpleGraph V} {kind : Option Bool}
    (t : Cotree G kind) : rootKind G = kind := by
  have h := Cotree.rootKind_cutGraph t false
  cases kind <;> exact h

private theorem signedUnion_cotree {I : Type} [Fintype I] [Nontrivial I]
    {X : I → Type} [∀ i, Finite (X i)] (G : ∀ i, SimpleGraph (X i))
    (join : Bool) (hp : ∀ i, (G i).IsP4Free)
    (kind : I → Option Bool) (alt : ∀ i, kind i ≠ some join)
    (child : ∀ i, Cotree (G i) (kind i)) :
    ∃ t : Cotree (signedUnion G join) (some join),
      t.hierarchyCode = Encodable.encode (Finset.univ.val.map fun i => (child i).hierarchyCode) := by
  let H := signedUnion G join
  let hc i := cut_connected_of_kind (child i) join (alt i)
  let U := unionGraphs (fun i => cutGraph (G i) join)
  have hcut : cutGraph H join = U := cut_signedUnion G join
  let e : (cutGraph H join).ConnectedComponent ≃ I :=
    (Equiv.cast (congrArg ConnectedComponent hcut)).trans (unionComponentIndex hc)
  have arity : Nontrivial (cutGraph H join).ConnectedComponent := e.symm.injective.nontrivial
  have transport {K : SimpleGraph (Σ i, X i)} (eq : K = U) (D : K.ConnectedComponent) :
      G ((unionComponentIndex hc) (cast (congrArg ConnectedComponent eq) D)) ≃g
        H.induce D.supp := by
    cases eq
    exact unionFiberIso G join hc D
  let iso (C : (cutGraph H join).ConnectedComponent) : G (e C) ≃g H.induce C.supp :=
    transport hcut C
  let childTree (C : (cutGraph H join).ConnectedComponent) :
      Cotree (H.induce C.supp) (kind (e C)) := by
    letI : Nonempty C.supp := C.nonempty_supp.to_subtype
    have hk := (Cotree.rootKind_iso (iso C)).symm.trans (rootKind_of_cotree (child (e C)))
    have ht := (exists_cotree ((signedUnion_p4Free join hp).induce
      C.supp).not_pathGraph_four_isIndContained).some
    exact hk ▸ ht
  refine ⟨.node join arity (kind ∘ e) (fun C => alt (e C)) childTree, ?_⟩
  rw [Cotree.hierarchy_code_node]
  apply congrArg Encodable.encode
  letI : Fintype (cutGraph H join).ConnectedComponent := Fintype.ofFinite _
  calc
    _ = Finset.univ.val.map (fun C => (child (e C)).hierarchyCode) := by
      exact Multiset.map_congr rfl fun C _ => (Cotree.hierarchy_code_eq_of_iso
        (child (e C)) false (childTree C) (iso C)).symm
    _ = _ := (Multiset.map_map _ _ _).symm.trans
      (congrArg (Multiset.map fun i => (child i).hierarchyCode)
        (Multiset.map_univ_val_equiv e))

private theorem LeafGrading.realize {code n : ℕ} (h : LeafGrading code n) :
    ∀ join : Bool, ∃ (G : SimpleGraph (Fin n)) (kind : Option Bool) (t : Cotree G kind),
      G.IsP4Free ∧ t.hierarchyCode = code ∧ kind = if n = 1 then none else some join := by
  induction h with
  | leaf =>
    intro join
    let G : SimpleGraph (Fin 1) := ⊥
    refine ⟨G, none, .leaf 0 (fun w => Subsingleton.elim w 0), ?_, ?_, by simp⟩
    · intro a b c d hab
      exact False.elim hab
    · exact Cotree.hierarchy_code_leaf _ _
  | @node k arity code weight children ih =>
    intro join
    choose G kind t hp ht hk using fun i => ih i (!join)
    have alt (i : Fin k) : kind i ≠ some join := by
      rw [hk i]
      cases join <;> split <;> decide
    letI : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < k by omega))
    obtain ⟨T, hT⟩ := signedUnion_cotree G join hp kind alt t
    let H := signedUnion G join
    let e : (Σ i, Fin (weight i)) ≃ Fin (∑ i, weight i) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    let K := H.comap e.symm
    have hK : K.IsP4Free := (signedUnion_p4Free join hp).comap e.symm
    have hroot : rootKind K = some join :=
      (Cotree.rootKind_iso (SimpleGraph.Iso.comap e.symm H)).trans (rootKind_of_cotree T)
    have hsum : k ≤ ∑ i, weight i := by
      simpa using (Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => (children i).positive) : ∑ _i : Fin k, 1 ≤ ∑ i, weight i)
    letI : Nonempty (Fin (∑ i, weight i)) := ⟨⟨0, by omega⟩⟩
    let S := (exists_cotree hK.not_pathGraph_four_isIndContained).some
    refine ⟨K, rootKind K, S, hK, ?_, ?_⟩
    · calc
        S.hierarchyCode = T.hierarchyCode :=
          Cotree.hierarchy_code_eq_of_iso S false T (SimpleGraph.Iso.comap e.symm H)
        _ = _ := hT.trans (congrArg Encodable.encode (Multiset.map_congr rfl fun i _ => ht i))
    · simp [hroot, show (∑ i, weight i) ≠ 1 by omega]

/-- A code occurs at the root or below one child occurrence. -/
inductive CodeOccurs (pattern : ℕ) : ℕ → Prop
  | root : CodeOccurs pattern pattern
  | child {codes : Multiset ℕ} {c : ℕ} (hc : c ∈ codes) (ho : CodeOccurs pattern c) :
      CodeOccurs pattern (Encodable.encode codes)

private theorem codeOccurs_encode {pattern : ℕ} {codes : Multiset ℕ} :
    CodeOccurs pattern (Encodable.encode codes) ↔
      Encodable.encode codes = pattern ∨ ∃ c ∈ codes, CodeOccurs pattern c := by
  constructor
  · intro h
    generalize he : Encodable.encode codes = code at h
    cases h with
    | root => exact Or.inl rfl
    | child hc ho =>
      have eq := Encodable.encode_injective he
      exact Or.inr ⟨_, eq ▸ hc, ho⟩
  · rintro (he | ⟨c, hc, ho⟩)
    · exact he ▸ CodeOccurs.root
    · exact CodeOccurs.child hc ho

private theorem Cotree.hierarchy_occurs_iff_codeOccurs
    {V : Type} {G : SimpleGraph V} {kind : Option Bool} (t : Cotree G kind) (pattern : ℕ) :
    ∀ [Finite V], t.HierarchyOccurs pattern ↔ CodeOccurs pattern t.hierarchyCode := by
  induction t with
  | @leaf V G v unique =>
    intro _
    rw [Cotree.hierarchy_code_leaf, codeOccurs_encode]
    simp only [Multiset.notMem_zero, false_and, exists_false, or_false]
    constructor
    · rintro ⟨x, hx⟩
      have eq : x = (Cotree.leaf (G := G) v unique).hierarchy.root :=
        Subsingleton.elim (α := PUnit) _ _
      subst x
      exact (Cotree.hierarchy_code_leaf v unique).symm.trans hx
    · intro h
      exact ⟨_, (Cotree.hierarchy_code_leaf v unique).trans h⟩
  | @node V G join arity kind alt child ih =>
    intro _
    rw [Cotree.hierarchy_code_node, codeOccurs_encode]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_ | ⟨C, x⟩, hx⟩
      · exact Or.inl ((Cotree.hierarchy_code_node join arity kind alt child).symm.trans hx)
      · exact Or.inr ⟨_, ⟨C, rfl⟩, (ih C).mp
          ⟨x, (Cotree.subtree_code_child C x).symm.trans hx⟩⟩
    · rintro (h | ⟨_, ⟨C, rfl⟩, hc⟩)
      · exact ⟨_, (Cotree.hierarchy_code_node join arity kind alt child).trans h⟩
      · obtain ⟨x, hx⟩ := (ih C).mpr hc
        exact ⟨some ⟨C, x⟩, (Cotree.subtree_code_child C x).trans hx⟩

/-- One element per unsigned unordered hierarchy with exactly `n` leaves. -/
abbrev HierarchyClass (n : ℕ) := {code : ℕ // LeafGrading code n}

/-- The graded hierarchies avoiding a fixed whole descendant subtree. -/
abbrev AvoidingHierarchy (pattern n : ℕ) :=
  {s : HierarchyClass n // ¬ CodeOccurs pattern s.val}

/-- The connected portion of the unlabeled population. -/
abbrev ConnectedCographClass (n : ℕ) := {c : CographClass n // classConnected c}

private theorem classHierarchy_grade {n : ℕ} [Nonempty (Fin n)] (c : CographClass n) :
    LeafGrading (classHierarchy c).2 n := by
  induction c using Quotient.inductionOn with
  | h G =>
    change LeafGrading (canonicalCotree G).hierarchyCode n
    simpa using (canonicalCotree G).hierarchy_leafGrading

private theorem classHierarchy_sign {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) (c : CographClass n) :
    (classHierarchy c).1 = some ((classHierarchy c).1.getD false) ∧
      (classConnected c ↔ (classHierarchy c).1 = some true) := by
  induction c using Quotient.inductionOn with
  | h G =>
    have hnt : Nontrivial (Fin n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < n by omega))
    have hns : ¬ Subsingleton (Fin n) := not_subsingleton_iff_nontrivial.mpr hnt
    change rootKind G.val = some ((rootKind G.val).getD false) ∧
      (G.val.Connected ↔ rootKind G.val = some true)
    by_cases hc : G.val.Connected <;> simp [rootKind, hns, hc]

/-- At orders at least two, each unsigned hierarchy has one union and one join realization. -/
def classHierarchyEquiv {n : ℕ} (hn : 2 ≤ n) :
    CographClass n ≃ HierarchyClass n × Bool := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine Equiv.ofBijective (fun c =>
    (⟨(classHierarchy c).2, classHierarchy_grade c⟩, (classHierarchy c).1.getD false)) ⟨?_, ?_⟩
  · intro c d h
    apply classHierarchy_injective
    exact Prod.ext ((classHierarchy_sign hn c).1.trans
      ((congrArg (fun p : HierarchyClass n × Bool => some p.2) h).trans
        (classHierarchy_sign hn d).1.symm))
      (congrArg (fun p : HierarchyClass n × Bool => p.1.val) h)
  · rintro ⟨s, join⟩
    obtain ⟨G, kind, t, hp, ht, hk⟩ := s.property.realize join
    let A : {H : SimpleGraph (Fin n) // H.IsP4Free} := ⟨G, hp⟩
    refine ⟨Quotient.mk _ A, Prod.ext (Subtype.ext ?_) ?_⟩
    · exact (Cotree.hierarchy_code_eq_of_iso (canonicalCotree A) false t
        SimpleGraph.Iso.refl).trans ht
    · change (rootKind G).getD false = join
      rw [rootKind_of_cotree t, hk, if_neg (by omega : n ≠ 1)]
      rfl

private theorem classConnected_iff_sign {n : ℕ} (hn : 2 ≤ n) (c : CographClass n) :
    classConnected c ↔ (classHierarchyEquiv hn c).2 = true := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  change classConnected c ↔ (classHierarchy c).1.getD false = true
  rw [(classHierarchy_sign hn c).2]
  cases h : (classHierarchy c).1 with
  | none => simp
  | some b => simp

/-- Exactly the join realization belongs to the connected population. -/
def connectedHierarchyEquiv {n : ℕ} (hn : 2 ≤ n) :
    ConnectedCographClass n ≃ HierarchyClass n where
  toFun c := (classHierarchyEquiv hn c.val).1
  invFun s := ⟨(classHierarchyEquiv hn).symm (s, true),
    (classConnected_iff_sign hn _).mpr (congrArg Prod.snd
      ((classHierarchyEquiv hn).apply_symm_apply (s, true)))⟩
  left_inv c := by
    apply Subtype.ext
    apply (classHierarchyEquiv hn).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl ((classConnected_iff_sign hn c.val).mp c.property).symm
  right_inv s := congrArg Prod.fst ((classHierarchyEquiv hn).apply_symm_apply (s, true))

instance {n : ℕ} : Finite (HierarchyClass n) := by
  by_cases h : 2 ≤ n
  · exact Finite.of_surjective (fun c => (classHierarchyEquiv h c).1)
      (fun s => ⟨(classHierarchyEquiv h).symm (s, false), congrArg Prod.fst
        ((classHierarchyEquiv h).apply_symm_apply (s, false))⟩)
  · have he (s : HierarchyClass n) : s.val = Encodable.encode (0 : Multiset ℕ) := by
      obtain ⟨c, hc⟩ := s
      change c = _
      cases hc with
      | leaf => rfl
      | @node k arity code weight children =>
        exfalso
        apply h
        have hs : ∑ _i : Fin k, 1 ≤ ∑ i, weight i :=
          Finset.sum_le_sum fun i _ => (children i).positive
        exact arity.trans (by simpa using hs)
    exact Finite.of_injective (fun _ : HierarchyClass n => PUnit.unit)
      (fun s t _ => Subtype.ext ((he s).trans (he t).symm))

/-- The cardinalities of the connected and full unlabeled populations. -/
theorem cograph_population_counts {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (ConnectedCographClass n) = Nat.card (HierarchyClass n) ∧
      Nat.card (CographClass n) = 2 * Nat.card (HierarchyClass n) := by
  refine ⟨Nat.card_congr (connectedHierarchyEquiv hn), ?_⟩
  rw [Nat.card_congr (classHierarchyEquiv hn), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.mul_comm]

/-- Singleton fibers of the Laplacian polynomial within a chosen population. -/
abbrev SingletonLapFiber {n : ℕ} (population : CographClass n → Prop) :=
  {c : CographClass n // population c ∧
    ∀ d, population d → classLapCharpoly d = classLapCharpoly c → d = c}

private theorem classHierarchy_occurs_iff {n : ℕ} (hn : 2 ≤ n)
    (pattern : ℕ) (c : CographClass n) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    classHierarchyOccurs pattern c ↔ CodeOccurs pattern (classHierarchyEquiv hn c).1.val := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  induction c using Quotient.inductionOn with
  | h G =>
    change (canonicalCotree G).HierarchyOccurs pattern ↔
      CodeOccurs pattern (canonicalCotree G).hierarchyCode
    exact (canonicalCotree G).hierarchy_occurs_iff_codeOccurs pattern

private theorem singleton_bounds_of_occurrence {n pattern : ℕ} (hn : 2 ≤ n)
    (mate : ∀ c : CographClass n, CodeOccurs pattern (classHierarchyEquiv hn c).1.val →
      ∃ d : CographClass n, d ≠ c ∧ classLapCharpoly d = classLapCharpoly c ∧
        (classConnected d ↔ classConnected c)) :
    Nat.card (SingletonLapFiber (@classConnected n)) ≤ Nat.card (AvoidingHierarchy pattern n) ∧
    Nat.card (SingletonLapFiber (n := n) (fun _ => True)) ≤
      2 * Nat.card (AvoidingHierarchy pattern n) := by
  let e := classHierarchyEquiv hn
  have avoiding (population : CographClass n → Prop)
      (closed : ∀ c d, (classConnected d ↔ classConnected c) → population c → population d)
      (c : SingletonLapFiber population) : ¬ CodeOccurs pattern (e c.val).1.val := by
    intro ho
    obtain ⟨d, hne, heq, hc⟩ := mate c.val ho
    exact hne (c.property.2 d (closed c.val d hc c.property.1) heq)
  let f (c : SingletonLapFiber (@classConnected n)) :
      AvoidingHierarchy pattern n :=
    ⟨(e c.val).1, avoiding _ (fun _ _ hc => hc.mpr) c⟩
  let g (c : SingletonLapFiber (n := n) (fun _ => True)) :
      AvoidingHierarchy pattern n × Bool :=
    (⟨(e c.val).1, avoiding _ (fun _ _ _ _ => trivial) c⟩, (e c.val).2)
  have hf : Function.Injective f := by
    intro c d h
    apply Subtype.ext
    have hh : connectedHierarchyEquiv hn ⟨c.val, c.property.1⟩ =
        connectedHierarchyEquiv hn ⟨d.val, d.property.1⟩ :=
      congrArg Subtype.val h
    exact congrArg (fun x : ConnectedCographClass n => x.val)
      ((connectedHierarchyEquiv hn).injective hh)
  have hg : Function.Injective g := by
    intro c d h
    apply Subtype.ext
    apply e.injective
    exact Prod.ext (congrArg (fun x : AvoidingHierarchy _ _ × Bool => x.1.val) h)
      (congrArg (fun x : AvoidingHierarchy pattern n × Bool => x.2) h)
  refine ⟨Nat.card_le_card_of_injective f hf, ?_⟩
  have h := Nat.card_le_card_of_injective g hg
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.mul_comm] at h

open Classical in
private theorem singleton_bounds_of_pair {P : Type} [Fintype P] [Nonempty P]
    {A B : SimpleGraph P} (a : Cotree A (some false))
    (hB : B.IsP4Free) (hAd : ¬A.Connected) (hBd : ¬B.Connected)
    (hAB : ¬Nonempty (A ≃g B)) (hpoly : lapCharpoly A = lapCharpoly B)
    {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (SingletonLapFiber (@classConnected n)) ≤
      Nat.card (AvoidingHierarchy a.hierarchyCode n) ∧
    Nat.card (SingletonLapFiber (n := n) (fun _ => True)) ≤
      2 * Nat.card (AvoidingHierarchy a.hierarchyCode n) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply singleton_bounds_of_occurrence hn
  intro c hc
  have ho := (classHierarchy_occurs_iff hn a.hierarchyCode c).mpr hc
  rw [lapCharpoly_eq A, lapCharpoly_eq B] at hpoly
  exact exists_class_mate_of_hierarchy_occurs (n := n) (A := A) (B := B)
    a hB hAd hBd hAB hpoly c ho

open Classical in
private theorem exists_pattern_of_pair {P : Type} [Fintype P] [Nonempty P] [Nontrivial P]
    {A B : SimpleGraph P}
    (hA : A.IsP4Free) (hB : B.IsP4Free) (hAd : ¬ A.Connected) (hBd : ¬ B.Connected)
    (hAB : ¬ Nonempty (A ≃g B)) (hpoly : lapCharpoly A = lapCharpoly B) :
    ∃ p : HierarchyClass (Nat.card P), ∀ n : ℕ, 2 ≤ n →
      Nat.card (SingletonLapFiber (@classConnected n)) ≤ Nat.card (AvoidingHierarchy p.val n) ∧
      Nat.card (SingletonLapFiber (n := n) (fun _ => True)) ≤
        2 * Nat.card (AvoidingHierarchy p.val n) := by
  have hk : rootKind A = some false := by
    have hns : ¬ Subsingleton P := not_subsingleton_iff_nontrivial.mpr inferInstance
    simp [rootKind, hns, hAd]
  have ht : Nonempty (Cotree A (some false)) := by
    rw [← hk]
    exact exists_cotree hA.not_pathGraph_four_isIndContained
  obtain ⟨a⟩ := ht
  exact ⟨⟨a.hierarchyCode, a.hierarchy_leafGrading⟩,
    fun n hn => singleton_bounds_of_pair (P := P) (A := A) (B := B) a hB hAd hBd hAB hpoly hn⟩

open Classical in
/-- A seven-leaf forbidden hierarchy bounds the singleton Laplacian fibers
within both the full unlabeled population and its connected subtype. -/
theorem seven_leaf_singleton_bounds :
    ∃ pattern : HierarchyClass 7, ∀ n : ℕ, 2 ≤ n →
      Nat.card (SingletonLapFiber (@classConnected n)) ≤ Nat.card (AvoidingHierarchy pattern.val n) ∧
      Nat.card (SingletonLapFiber (n := n) (fun _ => True)) ≤
        2 * Nat.card (AvoidingHierarchy pattern.val n) := by
  obtain ⟨A, B, hA, hB, hAd, hBd, hAB, hpoly⟩ :=
    CographLaplacianPair.exists_disconnected_cograph_lapCospectral_pair
  have hp : lapCharpoly A = lapCharpoly B := by
    simpa only [← lapCharpoly_eq] using hpoly
  have h := exists_pattern_of_pair (P := Fin 7) (A := A) (B := B) hA hB hAd hBd hAB hp
  rw [Nat.card_fin] at h
  exact h

private def binaryHierarchy {j k : ℕ} (a : HierarchyClass j) (b : HierarchyClass k) :
    HierarchyClass (j + k) := by
  refine ⟨Encodable.encode ({a.val, b.val} : Multiset ℕ), ?_⟩
  have hu : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
  have h := LeafGrading.node (k := 2) le_rfl ![a.val, b.val] ![j, k] (by
    intro i
    fin_cases i
    · exact a.property
    · exact b.property)
  simpa [hu, Fin.sum_univ_two] using h

/-- Binary rooting loses at most the order of the two children. -/
theorem hierarchy_binary_count (j k : ℕ) :
    Nat.card (HierarchyClass j) * Nat.card (HierarchyClass k) ≤
      2 * Nat.card (HierarchyClass (j + k)) := by
  let f (p : HierarchyClass j × HierarchyClass k) : HierarchyClass (j + k) × Bool :=
    (binaryHierarchy p.1 p.2, decide (p.1.val ≤ p.2.val))
  have hf : Function.Injective f := by
    intro p q h
    have hm : ({p.1.val, p.2.val} : Multiset ℕ) = {q.1.val, q.2.val} :=
      Encodable.encode_injective (congrArg (fun x => x.1.val) h)
    have hs : decide (p.1.val ≤ p.2.val) = decide (q.1.val ≤ q.2.val) :=
      congrArg Prod.snd h
    have hmem : p.1.val ∈ ({q.1.val, q.2.val} : Multiset ℕ) := hm ▸ by simp
    have pair : p.1.val = q.1.val ∨ p.1.val = q.2.val := by simpa using hmem
    rcases pair with he | he
    · have h' : p.2.val = q.2.val := by simpa [he] using hm
      exact Prod.ext (Subtype.ext he) (Subtype.ext h')
    · have h' : p.2.val = q.1.val := by
        have swap : ({q.1.val, q.2.val} : Multiset ℕ) = {q.2.val, q.1.val} :=
          Multiset.pair_comm _ _
        simpa [he] using hm.trans swap
      have same : q.1.val = q.2.val := by
        rw [he, h'] at hs
        apply Nat.le_antisymm
        · by_contra hn
          have hle : q.2.val ≤ q.1.val := by omega
          simp [hn, hle] at hs
        · by_contra hn
          have hle : q.1.val ≤ q.2.val := by omega
          simp [hn, hle] at hs
      exact Prod.ext (Subtype.ext (he.trans same.symm)) (Subtype.ext (h'.trans same))
  have h := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.mul_comm (Nat.card (HierarchyClass (j + k))) 2] using h

/-- The leaf count is determined by the unsigned code. -/
theorem LeafGrading.unique {code j k : ℕ} (hj : LeafGrading code j) (hk : LeafGrading code k) :
    j = k := by
  obtain ⟨G, kind, t, _, ht, hkind⟩ := hj.realize false
  obtain ⟨H, kind', s, _, hs, hkind'⟩ := hk.realize false
  obtain ⟨e⟩ := Cotree.iso_of_hierarchy_code_eq t false s (ht.trans hs.symm) (by
    intro a b ha hb
    have hsign {n : ℕ} {c : Bool} (h : (if n = 1 then none else some false) = some c) :
        c = false := by
      split at h
      · contradiction
      · exact (Option.some.inj h).symm
    rw [hsign (hkind.symm.trans ha), hsign (hkind'.symm.trans hb)]
    rfl)
  simpa only [Nat.card_fin] using Nat.card_congr e.toEquiv

/-- A whole descendant subtree with the same number of leaves as the host is the root.
A proper descendant has strictly fewer leaves. -/
theorem LeafGrading.eq_or_lt_of_occurs {pattern code m n : ℕ}
    (hp : LeafGrading pattern m) (hc : LeafGrading code n) (ho : CodeOccurs pattern code) :
    code = pattern ∨ m < n := by
  induction hc with
  | leaf =>
    have h := codeOccurs_encode.mp ho
    exact Or.inl (by simpa using h)
  | @node k arity code weight children ih =>
    rcases codeOccurs_encode.mp ho with h | ⟨c, hm, hchild⟩
    · exact Or.inl h
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hm
      have hle : m ≤ weight i := by
        rcases ih i hchild with eq | lt
        · have hi : LeafGrading pattern (weight i) := eq ▸ children i
          exact (hp.unique hi).le
        · exact lt.le
      letI : Nontrivial (Fin k) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < k by omega))
      obtain ⟨j, hji⟩ := exists_ne i
      have hsum : ∑ x : Fin k, (if x = i then weight i else 0) < ∑ x, weight x := by
        apply Finset.sum_lt_sum
        · intro x _
          by_cases h : x = i
          · simp [h]
          · simp [h]
        · exact ⟨j, Finset.mem_univ j, by simpa [hji] using (children j).positive⟩
      exact Or.inr (hle.trans_lt (by simpa using hsum))

/-- A nonleaf avoider consists of a multiset of avoiding children whose root code
differs from the forbidden pattern. The index retains every child occurrence. -/
theorem avoidingHierarchy_node_iff {pattern code n : ℕ} (hn : 2 ≤ n) :
    LeafGrading code n ∧ ¬ CodeOccurs pattern code ↔
      ∃ (k : ℕ) (_ : 2 ≤ k) (children : Fin k → Σ m, AvoidingHierarchy pattern m),
        code = Encodable.encode (Finset.univ.val.map (fun i => (children i).2.val.val)) ∧
        n = ∑ i, (children i).1 ∧ code ≠ pattern := by
  constructor
  · rintro ⟨h, ha⟩
    cases h with
    | leaf => omega
    | @node k arity code weight children =>
      have hncode : Encodable.encode (Finset.univ.val.map code) ≠ pattern := by
        intro eq
        exact ha (eq ▸ CodeOccurs.root)
      have hav (i : Fin k) : ¬ CodeOccurs pattern (code i) := by
        intro ho
        exact ha (.child (Multiset.mem_map.mpr ⟨i, by simp, rfl⟩) ho)
      exact ⟨k, arity, fun i => ⟨weight i, ⟨⟨code i, children i⟩, hav i⟩⟩,
        rfl, rfl, hncode⟩
  · rintro ⟨k, arity, children, rfl, rfl, hne⟩
    refine ⟨.node arity _ _ (fun i => (children i).2.val.property), ?_⟩
    intro h
    rcases codeOccurs_encode.mp h with he | ⟨c, hm, hc⟩
    · exact hne he
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hm
      exact (children i).2.property hc

/-- The forbidden pattern removes exactly one hierarchy at its own leaf grade. -/
theorem avoidingHierarchy_card_same_grade {m : ℕ} (pattern : HierarchyClass m) :
    Nat.card (AvoidingHierarchy pattern.val m) = Nat.card (HierarchyClass m) - 1 := by
  let e : AvoidingHierarchy pattern.val m ≃ {s : HierarchyClass m // ¬ s = pattern} :=
    Equiv.subtypeEquivRight fun s => by
      constructor
      · intro ha he
        subst s
        exact ha CodeOccurs.root
      · intro he ho
        rcases pattern.property.eq_or_lt_of_occurs s.property ho with h | h
        · exact he (Subtype.ext h)
        · exact (Nat.lt_irrefl _ h).elim
  letI : Unique {s : HierarchyClass m // s = pattern} :=
    ⟨⟨⟨pattern, rfl⟩⟩, fun s => Subtype.ext s.property⟩
  letI : Fintype (HierarchyClass m) := Fintype.ofFinite _
  letI : Fintype {s : HierarchyClass m // s = pattern} := Fintype.ofFinite _
  letI : Fintype {s : HierarchyClass m // ¬ s = pattern} := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_unique (α := {s : HierarchyClass m // s = pattern}), Nat.card_eq_fintype_card]

/-- A star realizes every positive leaf grade, with the single leaf at grade one. -/
theorem hierarchy_count_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.card (HierarchyClass n) := by
  apply Nat.card_pos_iff.mpr
  refine ⟨?_, inferInstance⟩
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst n
    exact ⟨⟨_, LeafGrading.leaf⟩⟩
  · have hs := LeafGrading.node (k := n) (by omega)
      (fun _ => Encodable.encode (0 : Multiset ℕ)) (fun _ => 1) (fun _ => LeafGrading.leaf)
    exact ⟨⟨_, by simpa using hs⟩⟩

#print axioms avoidingHierarchy_node_iff
#print axioms avoidingHierarchy_card_same_grade
#print axioms hierarchy_count_pos
#print axioms hierarchy_binary_count
#print axioms Cotree.hierarchy_leafGrading
#print axioms cograph_population_counts
#print axioms seven_leaf_singleton_bounds
#print axioms classHierarchy_injective
#print axioms exists_class_mate_of_hierarchy_occurs

end

end D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree
