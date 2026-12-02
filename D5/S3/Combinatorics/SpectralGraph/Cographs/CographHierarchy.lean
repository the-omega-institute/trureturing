/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/CographHierarchy
   generality: I
   mirror-B: none(waiver:covered-by-laplacian-cospectrality-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Realization and counting of graded cograph hierarchies. -/

import D5.S3.Combinatorics.SpectralGraph.Cographs.CographHierarchyCode
import D5.S3.Combinatorics.SpectralGraph.Cographs.CographLaplacianPair

/-! Realization and counting of graded cograph hierarchies. -/

namespace D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree

open SimpleGraph
open D5.S3.Combinatorics.UnorderedTrees ParentTree
open D5.S1.FixedPoints.RootedTransientTreeClassification
open D5.S1.FixedPoints.TransientTrees.RootedVertexReconstruction
open D5.S1.FixedPoints.TransientTrees.RootedVertexClassification

noncomputable section

attribute [local instance] Classical.propDecidable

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

theorem codeOccurs_encode {pattern : ℕ} {codes : Multiset ℕ} :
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
