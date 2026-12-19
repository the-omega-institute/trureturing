/- GID: D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Classify trees attaining equality in middle-graph total outer-connected domination. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Data.Sym.Sym2.Card
import D5.S3.Combinatorics.Graph.Domination.HypercubeWellTotalDomination

/-!
# Total outer-connected domination of middle graphs of trees

Problem 3.13 of Kazemnejad, Pahlavsay, Palezzato and Torielli asks which trees
attain equality with the order of the original tree.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.KazemnejadMiddleTreeDomination

open SimpleGraph
open D5.S3.Combinatorics.Graph.Domination.HypercubeWellTotalDomination (TotalDominates)

universe u
variable {V : Type u} (G : SimpleGraph V)

abbrev MiddleVertex := V ⊕ G.edgeSet

private theorem finiteEdgeSet [Finite V] : Finite G.edgeSet := by
  have : Finite (Sym2 V) := Sym2.finite_sym2_iff.mpr inferInstance
  infer_instance

attribute [local instance] finiteEdgeSet

private theorem finiteMiddleVertex [Finite V] : Finite (MiddleVertex G) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite G.edgeSet
  exact Finite.of_fintype (V ⊕ G.edgeSet)

attribute [local instance] finiteMiddleVertex

/-- The line graph together with the original vertices and the incidence edges. -/
def middle : SimpleGraph (MiddleVertex G) where
  Adj
    | .inl _, .inl _ => False
    | .inl v, .inr e => v ∈ (e : Sym2 V)
    | .inr e, .inl v => v ∈ (e : Sym2 V)
    | .inr e, .inr f => G.lineGraph.Adj e f
  symm := by
    constructor
    intro a b h
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact G.lineGraph.adj_symm h
  loopless := by
    constructor
    intro a
    cases a with
    | inl v => exact id
    | inr e => exact G.lineGraph.irrefl

private def edgeAt {a b : V} (h : G.Adj a b) : G.edgeSet := ⟨s(a,b), h⟩

private theorem edgeAt_swap {a b : V} (h : G.Adj a b) :
    edgeAt G h.symm = edgeAt G h := Subtype.ext Sym2.eq_swap

private theorem edge_cases (e : G.edgeSet) :
    ∃ (a b : V) (h : G.Adj a b), edgeAt G h = e := by
  rcases e with ⟨⟨a, b⟩, h⟩
  exact ⟨a, b, h, rfl⟩

private def footprint (z : MiddleVertex G) : Set V :=
  match z with
  | .inl v => {v}
  | .inr e => {v | v ∈ (e : Sym2 V)}

private theorem footprint_nonempty (z : MiddleVertex G) : (footprint G z).Nonempty := by
  cases z with
  | inl v => exact ⟨v, rfl⟩
  | inr e =>
    obtain ⟨a, b, h, rfl⟩ := edge_cases G e
    exact ⟨a, Sym2.mem_iff.mpr (Or.inl rfl)⟩

private theorem adjacent_footprints_intersect {x y : MiddleVertex G}
    (h : (middle G).Adj x y) : ∃ v, v ∈ footprint G x ∧ v ∈ footprint G y := by
  cases x with
  | inl v =>
    cases y with
    | inl w => exact h.elim
    | inr e => exact ⟨v, rfl, h⟩
  | inr e =>
    cases y with
    | inl v => exact ⟨v, h, rfl⟩
    | inr f => exact (lineGraph_adj_iff_exists.mp h).2

/-- All original vertices touched by a set of middle-graph vertices. -/
private def touched (R : Set (MiddleVertex G)) : Set V :=
  {v | ∃ z ∈ R, v ∈ footprint G z}

/-- Original vertices and internal edge vertices lying entirely inside S. -/
private def middleCore (S : Set V) : Set (MiddleVertex G) :=
  {z | footprint G z ⊆ S}

private theorem edge_mem_middleCore {S : Set V} {a b : V} (h : G.Adj a b) :
    Sum.inr (edgeAt G h) ∈ middleCore G S ↔ a ∈ S ∧ b ∈ S := by
  constructor
  · intro he
    exact ⟨he (Sym2.mem_iff.mpr (Or.inl rfl)), he (Sym2.mem_iff.mpr (Or.inr rfl))⟩
  · rintro ⟨ha, hb⟩ v hv
    change v ∈ s(a,b) at hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ha
    · exact hb

private theorem vertex_mem_middleCore {S : Set V} {v : V} :
    Sum.inl v ∈ middleCore G S ↔ v ∈ S := by
  change ({v} : Set V) ⊆ S ↔ v ∈ S
  exact Set.singleton_subset_iff

private theorem reachable_via {α β : Type*} {A : SimpleGraph α} {B : SimpleGraph β}
    (f : α → β) (step : ∀ ⦃a b⦄, A.Adj a b → B.Reachable (f a) (f b))
    {a b : α} (h : A.Reachable a b) : B.Reachable (f a) (f b) := by
  rw [reachable_eq_reflTransGen] at h ⊢
  exact Relation.ReflTransGen.lift' f
    (fun _ _ hab => (reachable_iff_reflTransGen ..).mp (step hab)) a b h

private def retainedGraph (R : Set (MiddleVertex G)) : SimpleGraph (touched G R) where
  Adj a b := ∃ h : G.Adj a.val b.val, Sum.inr (edgeAt G h) ∈ R
  symm := by
    constructor
    rintro a b ⟨h, he⟩
    exact ⟨h.symm, by rwa [edgeAt_swap]⟩
  loopless := by
    constructor
    rintro a ⟨h, _⟩
    exact G.irrefl h

private theorem retained_le (R : Set (MiddleVertex G)) :
    retainedGraph G R ≤ G.induce (touched G R) :=
  fun _ _ h => h.choose

private theorem reachable_in_footprint {R : Set (MiddleVertex G)} {z : MiddleVertex G}
    (hz : z ∈ R) {a b : touched G R} (ha : a.val ∈ footprint G z)
    (hb : b.val ∈ footprint G z) : (retainedGraph G R).Reachable a b := by
  cases z with
  | inl v =>
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst b
    exact .rfl
  | inr e =>
    obtain ⟨v, w, h, rfl⟩ := edge_cases G e
    change a.val ∈ s(v,w) at ha
    change b.val ∈ s(v,w) at hb
    by_cases hab : a = b
    · subst b
      exact .rfl
    rcases Sym2.mem_iff.mp ha with h₁ | h₁ <;> rcases Sym2.mem_iff.mp hb with h₂ | h₂
    · exact (hab (Subtype.ext (h₁.trans h₂.symm))).elim
    · have h' : G.Adj a.val b.val := by simpa only [h₁, h₂] using h
      have he : edgeAt G h' = edgeAt G h := Subtype.ext (by simp [edgeAt, h₁, h₂])
      have hadj : (retainedGraph G R).Adj a b := ⟨h', by rwa [he]⟩
      exact hadj.reachable
    · apply Reachable.symm
      have hh : (retainedGraph G R).Adj b a := by
        have h' : G.Adj b.val a.val := by simpa only [h₁, h₂] using h
        refine ⟨h', ?_⟩
        have he : edgeAt G h' = edgeAt G h := Subtype.ext (by simp [edgeAt, h₁, h₂])
        rwa [he]
      exact hh.reachable
    · exact (hab (Subtype.ext (h₁.trans h₂.symm))).elim

private theorem retained_connected {R : Set (MiddleVertex G)}
    (hc : ((middle G).induce R).Connected) : (retainedGraph G R).Connected := by
  classical
  let pick (z : R) : touched G R :=
    ⟨(footprint_nonempty G z.val).choose,
     z.val, z.property, (footprint_nonempty G z.val).choose_spec⟩
  have hpick (z : R) : (pick z).val ∈ footprint G z.val :=
    (footprint_nonempty G z.val).choose_spec
  have hstep {x y : R} (h : ((middle G).induce R).Adj x y) :
      (retainedGraph G R).Reachable (pick x) (pick y) := by
    obtain ⟨v, hx, hy⟩ := adjacent_footprints_intersect G h
    let a : touched G R := ⟨v, x.val, x.property, hx⟩
    exact (reachable_in_footprint G x.property (hpick x) (b := a) hx).trans
      (reachable_in_footprint G y.property hy (hpick y))
  have hne : Nonempty R := hc.nonempty
  refine { preconnected := ?_, nonempty := hne.map pick }
  intro a b
  obtain ⟨x, hx, hax⟩ := a.property
  obtain ⟨y, hy, hby⟩ := b.property
  let x' : R := ⟨x, hx⟩
  let y' : R := ⟨y, hy⟩
  exact (reachable_in_footprint G hx hax (hpick x')).trans
    ((reachable_via pick (fun _ _ h => hstep h) (hc x' y')).trans
      (reachable_in_footprint G hy (hpick y') hby))

/-- In a forest a connected set of middle vertices retains every internal
edge of the original vertex set it touches. -/
private theorem touched_saturation (hG : G.IsAcyclic) {R : Set (MiddleVertex G)}
    (hc : ((middle G).induce R).Connected) :
    (G.induce (touched G R)).IsTree ∧
      ∀ e : G.edgeSet, Sum.inr e ∈ R ↔ Sum.inr e ∈ middleCore G (touched G R) := by
  have hle := retained_le G R
  have hret := retained_connected G hc
  have ht : (G.induce (touched G R)).IsTree :=
    ⟨Connected.mono hle hret, hG.induce _⟩
  have hrev := (isTree_iff_minimal_connected.mp ht).le_of_le hret hle
  refine ⟨ht, ?_⟩
  intro e
  constructor
  · intro he v hv
    exact ⟨Sum.inr e, he, hv⟩
  · intro he
    obtain ⟨a, b, h, rfl⟩ := edge_cases G e
    obtain ⟨ha, hb⟩ := (edge_mem_middleCore G h).mp he
    have h' : (retainedGraph G R).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hrev h
    exact h'.choose_spec

private theorem subset_touched_core (R : Set (MiddleVertex G)) :
    R ⊆ middleCore G (touched G R) :=
  by
    intro z hz v hv
    exact ⟨z, hz, hv⟩

private theorem middleCore_connected {S : Set V} (hc : (G.induce S).Connected) :
    ((middle G).induce (middleCore G S)).Connected := by
  let incl (a : S) : middleCore G S :=
    ⟨Sum.inl a.val, (vertex_mem_middleCore G).mpr a.property⟩
  have hstep {a b : S} (h : (G.induce S).Adj a b) :
      ((middle G).induce (middleCore G S)).Reachable (incl a) (incl b) := by
    let e : middleCore G S :=
      ⟨Sum.inr (edgeAt G h), (edge_mem_middleCore G h).mpr ⟨a.property, b.property⟩⟩
    have ha : ((middle G).induce (middleCore G S)).Adj (incl a) e :=
      Sym2.mem_iff.mpr (Or.inl rfl)
    have hb : ((middle G).induce (middleCore G S)).Adj e (incl b) :=
      Sym2.mem_iff.mpr (Or.inr rfl)
    exact ha.reachable.trans hb.reachable
  have hreach (z : middleCore G S) :
      ∃ a : S, ((middle G).induce (middleCore G S)).Reachable z (incl a) := by
    obtain ⟨z, hz⟩ := z
    cases z with
    | inl v => exact ⟨⟨v, (vertex_mem_middleCore G).mp hz⟩, .rfl⟩
    | inr e =>
      obtain ⟨a, b, h, rfl⟩ := edge_cases G e
      let a' : S := ⟨a, ((edge_mem_middleCore G h).mp hz).1⟩
      have hadj : ((middle G).induce (middleCore G S)).Adj
          ⟨Sum.inr (edgeAt G h), hz⟩ (incl a') := Sym2.mem_iff.mpr (Or.inl rfl)
      exact ⟨a', hadj.reachable⟩
  refine { preconnected := ?_, nonempty := hc.nonempty.map incl }
  intro x y
  obtain ⟨a, ha⟩ := hreach x
  obtain ⟨b, hb⟩ := hreach y
  exact ha.trans ((reachable_via incl (fun _ _ h => hstep h) (hc a b)).trans hb.symm)

/-- A connected original vertex set in which every vertex has an outside neighbor. -/
private def BoundaryCore (S : Set V) : Prop :=
  (G.induce S).Connected ∧ ∀ a ∈ S, ∃ b ∉ S, G.Adj a b

def TotalOuterConnected (D : Finset (MiddleVertex G)) : Prop :=
  TotalDominates (middle G) D ∧ ((middle G).induce (↑D : Set (MiddleVertex G))ᶜ).Connected

private noncomputable def feasibleSizes : Set ℕ :=
  {d | ∃ D : Finset (MiddleVertex G), TotalOuterConnected G D ∧ D.card = d}

noncomputable def gammaTC : ℕ := sInf (feasibleSizes G)

private noncomputable def coreSizes : Set ℕ :=
  {k | ∃ S : Set V, BoundaryCore G S ∧ Nat.card S = k}

private noncomputable def coreNumber : ℕ := sSup (coreSizes G)

private theorem touched_boundaryCore (hG : G.IsAcyclic)
    {D : Finset (MiddleVertex G)} (hD : TotalOuterConnected G D) :
    BoundaryCore G (touched G (↑D : Set (MiddleVertex G))ᶜ) := by
  let R := (↑D : Set (MiddleVertex G))ᶜ
  obtain ⟨ht, he⟩ := touched_saturation G hG hD.2
  refine ⟨ht.connected, ?_⟩
  intro a ha
  obtain ⟨z, hz, haz⟩ := hD.1 (Sum.inl a)
  cases z with
  | inl v => exact haz.elim
  | inr e =>
    have hm : a ∈ (e : Sym2 V) := haz
    obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hm
    have hab : G.Adj a b := by
      have he' := e.property
      rwa [hb] at he'
    have heq : edgeAt G hab = e := Subtype.ext hb.symm
    refine ⟨b, ?_, hab⟩
    intro hs
    have hc := (edge_mem_middleCore G hab).mpr ⟨ha, hs⟩
    rw [heq] at hc
    exact ((he e).mpr hc : Sum.inr e ∉ D) hz

private noncomputable def outsideFinset [Finite V] (S : Set V) :
    Finset (MiddleVertex G) :=
  (Set.toFinite (middleCore G S)ᶜ).toFinset

private theorem outside_is_totalOuterConnected [Finite V] [Nontrivial V]
    (hc : G.Connected) {S : Set V} (hS : BoundaryCore G S) :
    TotalOuterConnected G (outsideFinset G S) := by
  classical
  let R := middleCore G S
  have hset : (↑(outsideFinset G S) : Set (MiddleVertex G))ᶜ = R := by
    simp [outsideFinset, R]
  have hout {z : MiddleVertex G} (hz : z ∉ R) : z ∈ outsideFinset G S := by
    simpa [outsideFinset, R] using hz
  have hedge {a b : V} (h : G.Adj a b) (hb : b ∉ S) :
      Sum.inr (edgeAt G h) ∉ R :=
    fun he => hb ((edge_mem_middleCore G h).mp he).2
  refine ⟨?_, by rw [hset]; exact middleCore_connected G hS.1⟩
  intro z
  cases z with
  | inl a =>
    by_cases ha : a ∈ S
    · obtain ⟨b, hb, hab⟩ := hS.2 a ha
      exact ⟨Sum.inr (edgeAt G hab), hout (hedge hab hb), Sym2.mem_iff.mpr (Or.inl rfl)⟩
    · obtain ⟨b, hab⟩ := hc.preconnected.exists_adj_of_nontrivial a
      exact ⟨Sum.inr (edgeAt G hab.symm), hout (hedge hab.symm ha),
        Sym2.mem_iff.mpr (Or.inr rfl)⟩
  | inr e =>
    obtain ⟨a, b, hab, rfl⟩ := edge_cases G e
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · obtain ⟨c, hc', hac⟩ := hS.2 a ha
        have hnot := hedge hac hc'
        have hne : edgeAt G hab ≠ edgeAt G hac := by
          intro heq
          apply hnot
          rw [← heq]
          exact (edge_mem_middleCore G hab).mpr ⟨ha, hb⟩
        exact ⟨Sum.inr (edgeAt G hac), hout hnot,
          lineGraph_adj_iff_exists.mpr ⟨hne, a,
            Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩⟩
      · exact ⟨Sum.inl b, hout (fun h => hb ((vertex_mem_middleCore G).mp h)),
          Sym2.mem_iff.mpr (Or.inr rfl)⟩
    · exact ⟨Sum.inl a, hout (fun h => ha ((vertex_mem_middleCore G).mp h)),
        Sym2.mem_iff.mpr (Or.inl rfl)⟩

private noncomputable def middleCoreEquiv (S : Set V) :
    S ⊕ (G.induce S).edgeSet ≃ middleCore G S := by
  let emb : G.induce S ↪g G := Embedding.induce S
  let f : S ⊕ (G.induce S).edgeSet → middleCore G S := fun x =>
    match x with
    | .inl a => ⟨.inl a.val, (vertex_mem_middleCore G).mpr a.property⟩
    | .inr e => ⟨.inr (emb.mapEdgeSet e), by
        obtain ⟨a, b, h, rfl⟩ := edge_cases (G.induce S) e
        exact (edge_mem_middleCore G h).mpr ⟨a.property, b.property⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have h := congrArg Subtype.val hxy
    rcases x with a | e <;> rcases y with b | d
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (emb.mapEdgeSet.injective (Sum.inr.inj h))
  · rintro ⟨a | e, hz⟩
    · exact ⟨Sum.inl ⟨a, (vertex_mem_middleCore G).mp hz⟩, rfl⟩
    · obtain ⟨a, b, h, rfl⟩ := edge_cases G e
      obtain ⟨ha, hb⟩ := (edge_mem_middleCore G h).mp hz
      let x : S := ⟨a, ha⟩
      let y : S := ⟨b, hb⟩
      have hxy : (G.induce S).Adj x y := h
      exact ⟨Sum.inr (edgeAt (G.induce S) hxy), rfl⟩

private theorem tree_edge_card [Finite V] (ht : G.IsTree) :
    Nat.card G.edgeSet + 1 = Nat.card V := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite G.edgeSet
  simpa only [Nat.card_eq_fintype_card, card_edgeSet] using ht.card_edgeFinset

private theorem middleCore_card [Finite V] {S : Set V} (ht : (G.induce S).IsTree) :
    Nat.card (middleCore G S) + 1 = 2 * Nat.card S := by
  rw [← Nat.card_congr (middleCoreEquiv G S), Nat.card_sum]
  have h := tree_edge_card _ ht
  omega

private theorem sizes_bounded [Finite V] : BddAbove (coreSizes G) := by
  refine ⟨Nat.card V, ?_⟩
  rintro _ ⟨S, _, rfl⟩
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private theorem coreSizes_nonempty [Nontrivial V] (hc : G.Connected) :
    (coreSizes G).Nonempty := by
  obtain ⟨a⟩ := hc.nonempty
  let S : Set V := {a}
  have : Nonempty S := ⟨⟨a, rfl⟩⟩
  have : Subsingleton S := ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  refine ⟨Nat.card S, S, ⟨Connected.of_subsingleton, ?_⟩, rfl⟩
  intro v hv
  have hEq : v = a := hv
  obtain ⟨b, hab⟩ := hc.preconnected.exists_adj_of_nontrivial a
  exact ⟨b, hab.ne.symm, hEq.symm ▸ hab⟩

private theorem partition_card {α : Type*} [Finite α] (S : Set α) :
    Nat.card S + Nat.card (Sᶜ : Set α) = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.Set.sumCompl S)

private theorem finset_subtype_card {α : Type*} (D : Finset α) :
    Nat.card (↑D : Set α) = D.card := by
  exact Nat.card_eq_finsetCard D

private theorem domination_lower [Finite V] (ht : G.IsTree)
    {D : Finset (MiddleVertex G)} (hD : TotalOuterConnected G D) :
    2 * (Nat.card V - coreNumber G) ≤ D.card := by
  let R := (↑D : Set (MiddleVertex G))ᶜ
  let S := touched G R
  have hR : Nat.card R ≤ Nat.card (middleCore G S) :=
    Nat.card_le_card_of_injective (Set.inclusion (subset_touched_core G R))
      (Set.inclusion_injective _)
  have htS : (G.induce S).IsTree := (touched_saturation G ht.isAcyclic hD.2).1
  have hcore := middleCore_card G htS
  have hmax : Nat.card S ≤ coreNumber G :=
    le_csSup (sizes_bounded G) ⟨S, touched_boundaryCore G ht.isAcyclic hD, rfl⟩
  have hpart : D.card + Nat.card R = Nat.card (MiddleVertex G) := by
    simpa only [finset_subtype_card] using partition_card (↑D : Set (MiddleVertex G))
  rw [Nat.card_sum] at hpart
  have htree := tree_edge_card G ht
  omega

/-- The minimum is twice the number of vertices outside a largest boundary core. -/
private theorem gammaTC_formula [Finite V] [Nontrivial V] (ht : G.IsTree) :
    gammaTC G = 2 * (Nat.card V - coreNumber G) := by
  classical
  have hmem : coreNumber G ∈ coreSizes G :=
    Nat.sSup_mem (coreSizes_nonempty G ht.connected) (sizes_bounded G)
  obtain ⟨S, hS, hk⟩ := hmem
  let D := outsideFinset G S
  have hD : TotalOuterConnected G D := outside_is_totalOuterConnected G ht.connected hS
  have hDmem : D.card ∈ feasibleSizes G := ⟨D, hD, rfl⟩
  have hpart : Nat.card (middleCore G S) + D.card = Nat.card (MiddleVertex G) := by
    rw [← finset_subtype_card D]
    simpa [D, outsideFinset] using partition_card (middleCore G S)
  rw [Nat.card_sum] at hpart
  have htree := tree_edge_card G ht
  have hcard := middleCore_card G (⟨hS.1, ht.isAcyclic.induce S⟩)
  have hsize : D.card = 2 * (Nat.card V - coreNumber G) := by omega
  apply le_antisymm
  · exact hsize ▸ csInf_le' hDmem
  · exact le_csInf ⟨D.card, hDmem⟩ (by
      rintro _ ⟨E, hE, rfl⟩
      exact domination_lower G ht hE)

/-- The ordinary corona with one fresh leaf at each vertex. -/
def leafCorona {W : Type u} (H : SimpleGraph W) : SimpleGraph (W ⊕ W) where
  Adj
    | .inl a, .inl b => H.Adj a b
    | .inl a, .inr b => a = b
    | .inr a, .inl b => b = a
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro a b h
    cases a <;> cases b
    · exact H.adj_symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    intro a
    cases a with
    | inl a => exact H.irrefl
    | inr a => exact id

private theorem leafCorona_connected {W : Type u} {H : SimpleGraph W} (hH : H.Connected) :
    (leafCorona H).Connected := by
  let incl : H →g leafCorona H :=
    { toFun := Sum.inl, map_rel' := fun h => h }
  have toBase (x : W ⊕ W) : ∃ a : W, (leafCorona H).Reachable x (incl a) := by
    cases x with
    | inl a => exact ⟨a, .rfl⟩
    | inr a =>
      have h : (leafCorona H).Adj (Sum.inr a) (incl a) := rfl
      exact ⟨a, h.reachable⟩
  refine { preconnected := ?_, nonempty := hH.nonempty.map incl }
  intro x y
  obtain ⟨a, ha⟩ := toBase x
  obtain ⟨b, hb⟩ := toBase y
  exact ha.trans (((hH a b).map incl).trans hb.symm)

def IsLeafCorona : Prop :=
  ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W),
    H.IsTree ∧ Nonempty (leafCorona H ≃g G)

private theorem unique_neighbor_in_connected_core (hG : G.IsAcyclic) {S : Set V}
    (hS : (G.induce S).Connected) {x : V} (hx : x ∉ S) {a b : S}
    (ha : G.Adj a.val x) (hb : G.Adj b.val x) : a = b := by
  let inc : G.induce S ↪g G := Embedding.induce S
  obtain ⟨p, hp⟩ := hS.exists_isPath a b
  let q := p.map inc.toHom
  have hq : q.IsPath := hp.map inc.injective
  have hnot : x ∉ q.support := by
    change x ∉ (p.map inc.toHom).support
    rw [Walk.support_map]
    rintro h
    obtain ⟨z, _, hz⟩ := List.mem_map.mp h
    exact hx (hz ▸ z.property)
  let r : G.Walk x b.val := Walk.cons ha.symm q
  have hr : r.IsPath := hq.cons hnot
  have hb' := hG.eq_snd_of_adj_start hr hb.symm r.end_mem_support
  have hsnd : r.snd = a.val := Walk.snd_cons q ha.symm
  exact Subtype.ext (hsnd.symm.trans hb'.symm)

private noncomputable def outsideChoice {S : Set V} (hS : BoundaryCore G S)
    (a : S) : (Sᶜ : Set V) :=
  ⟨(hS.2 a.val a.property).choose, (hS.2 a.val a.property).choose_spec.1⟩

private theorem outsideChoice_adj {S : Set V} (hS : BoundaryCore G S) (a : S) :
    G.Adj a.val (outsideChoice G hS a).val :=
  (hS.2 a.val a.property).choose_spec.2

private theorem outsideChoice_injective (hG : G.IsAcyclic) {S : Set V}
    (hS : BoundaryCore G S) : Function.Injective (outsideChoice G hS) := by
  intro a b hab
  exact unique_neighbor_in_connected_core G hG hS.1 (outsideChoice G hS a).property
    (outsideChoice_adj G hS a) (hab.symm ▸ outsideChoice_adj G hS b)

private theorem twice_core_le [Finite V] (hG : G.IsAcyclic) {S : Set V}
    (hS : BoundaryCore G S) : 2 * Nat.card S ≤ Nat.card V := by
  have h := Nat.card_le_card_of_injective _ (outsideChoice_injective G hG hS)
  have hpart := partition_card S
  omega

private theorem balanced_core_corona [Finite V] (hG : G.IsTree) {S : Set V}
    (hS : BoundaryCore G S) (hbal : 2 * Nat.card S = Nat.card V) : IsLeafCorona G := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite (Sᶜ : Set V)
  have hpart := partition_card S
  have hcard : Fintype.card S = Fintype.card (Sᶜ : Set V) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    omega
  let f : S ≃ (Sᶜ : Set V) :=
    Equiv.ofBijective (outsideChoice G hS) <|
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨outsideChoice_injective G hG.isAcyclic hS, hcard⟩
  let e := (Equiv.sumCongr (Equiv.refl S) f).trans (Equiv.Set.sumCompl S)
  let C := leafCorona (G.induce S)
  have hle : C.map e ≤ G := by
    rintro _ _ ⟨_, a, b, hab, rfl, rfl⟩
    rcases a with a | a <;> rcases b with b | b
    · exact hab
    · change a = b at hab
      subst b
      exact outsideChoice_adj G hS a
    · change b = a at hab
      subst b
      exact (outsideChoice_adj G hS a).symm
    · exact hab.elim
  have hC := leafCorona_connected hS.1
  have hm := (SimpleGraph.Iso.map e C).connected_iff.mp hC
  have hEq := (isTree_iff_minimal_connected.mp hG).eq_of_le hm hle
  refine ⟨S, inferInstance, G.induce S, ⟨hS.1, hG.isAcyclic.induce S⟩, ?_⟩
  have hi : C ≃g G :=
    Eq.mp (congrArg (fun X : SimpleGraph V => C ≃g X) hEq) (SimpleGraph.Iso.map e C)
  exact ⟨hi⟩

private theorem corona_has_balanced_core [Finite V] (hG : IsLeafCorona G) :
    ∃ S : Set V, BoundaryCore G S ∧ 2 * Nat.card S = Nat.card V := by
  obtain ⟨W, hfin, H, hH, ⟨e⟩⟩ := hG
  let := hfin
  let emb : H ↪g G :=
    { toFun := fun a => e (.inl a)
      inj' := fun _ _ h => Sum.inl.inj (e.injective h)
      map_rel_iff' := e.map_rel_iff }
  let S : Set V := Set.range emb
  have hIS := emb.isoInduceRange
  refine ⟨S, ⟨hIS.connected_iff.mp hH.connected, ?_⟩, ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨e (.inr a), ?_, e.toHom.map_adj (show (leafCorona H).Adj (.inl a) (.inr a) from rfl)⟩
    rintro ⟨b, hb⟩
    cases (show (Sum.inl b : W ⊕ W) = Sum.inr a from e.injective hb)
  · rw [← Nat.card_congr hIS.toEquiv, ← Nat.card_congr e.toEquiv, Nat.card_sum]
    omega

/-- The exact classification in Problem 3.13. -/
theorem result [Finite V] [Nontrivial V] (ht : G.IsTree) :
    gammaTC G = Nat.card V ↔ IsLeafCorona G := by
  rw [gammaTC_formula G ht]
  have hmem : coreNumber G ∈ coreSizes G :=
    Nat.sSup_mem (coreSizes_nonempty G ht.connected) (sizes_bounded G)
  obtain ⟨S, hS, hk⟩ := hmem
  have hbound := twice_core_le G ht.isAcyclic hS
  constructor
  · intro h
    exact balanced_core_corona G ht hS (by omega)
  · intro h
    obtain ⟨A, hA, hbal⟩ := corona_has_balanced_core G h
    have hmax : Nat.card A ≤ coreNumber G :=
      le_csSup (sizes_bounded G) ⟨A, hA, rfl⟩
    omega

end D5.S3.Combinatorics.Graph.Domination.KazemnejadMiddleTreeDomination
