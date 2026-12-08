/- GID: D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Tutte]
   utility: none
   digest: Tight Tutte deletion and simultaneous exposure give a matching barrier. -/

import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fintype.Sum

/-! Tight odd-component counting and matching exposure in finite simple graphs. -/

namespace D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure

open SimpleGraph

section Tutte

universe u v
variable {V : Type u} {W : Type v}

private abbrev delete (H : SimpleGraph V) (A : Set V) : H.Subgraph :=
  (⊤ : H.Subgraph).deleteVerts A

private theorem mem_delete {H : SimpleGraph V} {A : Set V} {x : V} :
    x ∈ (delete H A).verts ↔ x ∉ A := by
  simp only [delete, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
    Set.mem_univ, true_and]

private theorem delete_adj {H : SimpleGraph V} {A : Set V} (x y : (delete H A).verts) :
    (delete H A).coe.Adj x y ↔ H.Adj x.1 y.1 := by
  simp [Subgraph.coe_adj, mem_delete.mp x.2, mem_delete.mp y.2]

/-- Added vertices are universal and the original induced graph is unchanged. -/
private def addUniversal (H : SimpleGraph V) (W : Type v) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl x, .inl y => H.Adj x y
    | .inr x, .inr y => x ≠ y
    | .inl _, .inr _ | .inr _, .inl _ => True
  symm := ⟨by
    intro x y
    cases x <;> cases y
    · exact H.adj_symm
    · exact id
    · exact id
    · exact Ne.symm⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl x => exact H.irrefl
    | inr x => exact fun h => h rfl⟩

private theorem inr_isUniversal (H : SimpleGraph V) (w : W) :
    (addUniversal H W).IsUniversal (Sum.inr w) := by
  intro z h
  cases z with
  | inl => trivial
  | inr z => exact fun e => h (congrArg Sum.inr e)

private theorem odd_ncard_delete [Finite V] (H : SimpleGraph V) (A : Set V) :
    Odd (delete H A).coe.oddComponents.ncard ↔ Odd Aᶜ.ncard := by
  rw [odd_ncard_oddComponents, Nat.card_coe_set_eq]
  have hv : (delete H A).verts = Aᶜ := Set.ext fun _ => mem_delete
  rw [hv]

private theorem odd_ncard_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.oddComponents.ncard = H.oddComponents.ncard := by
  have h (c : G.ConnectedComponent) : c.supp.ncard = (e.connectedComponentEquiv c).supp.ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr (c.isoEquivSupp e)
  have he : G.oddComponents ≃ H.oddComponents :=
    e.connectedComponentEquiv.subtypeEquiv fun c => by
      change Odd c.supp.ncard ↔ Odd (e.connectedComponentEquiv c).supp.ncard
      rw [h]
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr he

private theorem all_added_mem_violator [Finite V] [Finite W] (H : SimpleGraph V)
    (heven : Even (Nat.card (V ⊕ W))) {B : Set (V ⊕ W)}
    (hB : (addUniversal H W).IsTutteViolator B) (w : W) : Sum.inr w ∈ B := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  by_contra hw
  let z : (delete (addUniversal H W) B).verts := ⟨Sum.inr w, mem_delete.mpr hw⟩
  have reach (x : (delete (addUniversal H W) B).verts) :
      (delete (addUniversal H W) B).coe.Reachable z x := by
    by_cases e : z = x
    · rw [e]
    · apply Adj.reachable
      exact (delete_adj z x).mpr (inr_isUniversal H w (fun h => e (Subtype.ext h)))
  have hconn : (delete (addUniversal H W) B).coe.Preconnected :=
    fun x y => (reach x).symm.trans (reach y)
  let := hconn.subsingleton_connectedComponent
  have hle := Set.ncard_le_one_of_subsingleton (delete (addUniversal H W) B).coe.oddComponents
  change B.ncard < (delete (addUniversal H W) B).coe.oddComponents.ncard at hB
  have hb0 : B.ncard = 0 := by omega
  have hb : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp hb0
  have hodd : Odd (delete (addUniversal H W) B).coe.oddComponents.ncard := by
    have hcard : (delete (addUniversal H W) B).coe.oddComponents.ncard = 1 := by omega
    simp [hcard]
  have hoddV := (odd_ncard_delete (addUniversal H W) B).mp hodd
  rw [hb, Set.compl_empty, Set.ncard_univ] at hoddV
  exact (Nat.not_odd_iff_even.mpr heven) hoddV

private noncomputable def deleteIso (H : SimpleGraph V) (B : Set (V ⊕ W))
    (hB : ∀ w : W, Sum.inr w ∈ B) :
    (delete H (Sum.inl ⁻¹' B)).coe ≃g (delete (addUniversal H W) B).coe := by
  let f (x : (delete H (Sum.inl ⁻¹' B)).verts) :
      (delete (addUniversal H W) B).verts :=
    ⟨Sum.inl x.val, (mem_delete (H := addUniversal H W)).mpr
      ((mem_delete (H := H)).mp x.property)⟩
  have hf : Function.Injective f := by
    intro x y e
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val e))
  have hs : Function.Surjective f := by
    rintro ⟨x | w, hx⟩
    · refine ⟨⟨x, (mem_delete (H := H)).mpr ?_⟩, rfl⟩
      exact (mem_delete (H := addUniversal H W)).mp hx
    · exact False.elim ((mem_delete.mp hx) (hB w))
  refine ⟨Equiv.ofBijective f ⟨hf, hs⟩, ?_⟩
  intro x y
  rw [delete_adj, delete_adj]
  rfl

private theorem ncard_of_all_added_mem [Finite V] [Finite W] (B : Set (V ⊕ W))
    (hB : ∀ w : W, Sum.inr w ∈ B) :
    B.ncard = (Sum.inl ⁻¹' B).ncard + Nat.card W := by
  have heq : B = Sum.inl '' (Sum.inl ⁻¹' B) ∪ Set.range Sum.inr := by
    ext x
    cases x with
    | inl x => simp [Set.mem_image, Set.mem_range]
    | inr w => simp [hB w]
  calc
    B.ncard = (Sum.inl '' (Sum.inl ⁻¹' B) ∪ Set.range Sum.inr).ncard :=
      congrArg Set.ncard heq
    _ = (Sum.inl ⁻¹' B).ncard + Nat.card W := by
      rw [Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_range_of_injective Sum.inr_injective]
      exact Set.disjoint_left.mpr (by rintro a ⟨x, _, rfl⟩ ⟨w, h⟩; cases h)

/-- For a matching, the matched vertex count is twice the edge count. -/
theorem matching_verts_ncard {H : SimpleGraph V} {M : H.Subgraph} [Finite M.verts]
    (hM : M.IsMatching) : M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite M.verts
  have hEdge : M.coe.edgeFinset.card = M.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, ← M.image_coe_edgeSet_coe]
    exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  rw [← hEdge, ← M.coe.sum_degrees_eq_twice_card_edges]
  rw [← Set.fintypeCard_eq_ncard]
  trans ∑ _x : M.verts, 1
  · simp
  · apply Finset.sum_congr rfl
    intro x _
    symm
    refine (@SimpleGraph.degree_eq_one_iff_existsUnique_adj _ M.coe x (Subtype.fintype _)).2 ?_
    obtain ⟨y, hxy, hy⟩ := hM x.2
    exact ⟨⟨y, M.edge_vert hxy.symm⟩, hxy, fun z hz => Subtype.ext (hy z hz)⟩

/-- Every odd component contains an exposed vertex or sends a matching edge to the deletion set. -/
private theorem odd_component_account [Finite V] {H : SimpleGraph V}
    {M : H.Subgraph} (hM : M.IsMatching) {A : Set V}
    (c : (delete H A).coe.oddComponents) :
    ∃ x : (delete H A).verts, x ∈ c.val.supp ∧
      (x.val ∉ M.verts ∨ ∃ a ∈ A, M.Adj x.val a) := by
  classical
  by_contra! hn
  let S : Set V := Subtype.val '' c.val.supp
  have hS : S.ncard = c.val.supp.ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  have hmatched (x : (delete H A).verts) (hx : x ∈ c.val.supp) : x.val ∈ M.verts :=
    (hn x hx).1
  have hnoCross (x : (delete H A).verts) (hx : x ∈ c.val.supp)
      {y : V} (hxy : M.Adj x.val y) : y ∉ A :=
    fun hy => (hn x hx).2 y hy hxy
  have hMS : (M.induce S).IsMatching := by
    intro x hx
    change x ∈ S at hx
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y, hxy, huniq⟩ := hM (hmatched x' hx')
    let y' : (delete H A).verts := ⟨y, mem_delete.mpr (hnoCross x' hx' hxy)⟩
    have hy' : y' ∈ c.val.supp :=
      (c.val.mem_supp_congr_adj ((delete_adj x' y').mpr hxy.adj_sub)).mp hx'
    refine ⟨y, ⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩, hxy⟩, ?_⟩
    intro z hz
    exact huniq z hz.2.2
  have hcount := matching_verts_ncard hMS
  change S.ncard = _ at hcount
  have heven : Even S.ncard := even_iff_exists_two_mul.mpr ⟨_, hcount⟩
  exact (Nat.not_even_iff_odd.mpr c.property) (hS ▸ heven)

/-- The deleted and exposed vertices bound the number of odd components. -/
private theorem odd_ncard_le_delete_add_exposed [Finite V] {H : SimpleGraph V}
    {M : H.Subgraph} (hM : M.IsMatching) (A : Set V) :
    (delete H A).coe.oddComponents.ncard ≤ A.ncard + M.vertsᶜ.ncard := by
  classical
  choose x hx hcase using fun c : (delete H A).coe.oddComponents =>
    odd_component_account hM c
  have h (c : (delete H A).coe.oddComponents) :
      ∃ z : ↥A ⊕ ↥(M.vertsᶜ),
        (match z with
         | .inl a => M.Adj (x c).val a.val
         | .inr v => (x c).val = v.val) := by
    rcases hcase c with hfree | ⟨a, ha, hadj⟩
    · exact ⟨.inr ⟨(x c).val, hfree⟩, rfl⟩
    · exact ⟨.inl ⟨a, ha⟩, hadj⟩
  choose f hf using h
  have hf_inj : Function.Injective f := by
    intro c e hce
    have he := hf e
    rw [← hce] at he
    have hc := hf c
    have hxy : (x c).val = (x e).val := by
      cases hfc : f c with
      | inl a => exact hM.eq_of_adj_right (by simpa [hfc] using hc) (by simpa [hfc] using he)
      | inr z =>
          have hc' : (x c).val = z.val := by simpa [hfc] using hc
          have he' : (x e).val = z.val := by simpa [hfc] using he
          exact hc'.trans he'.symm
    have heq : x c = x e := Subtype.ext hxy
    have he' : x c ∈ e.val.supp := heq ▸ hx e
    exact Subtype.ext (ConnectedComponent.eq_of_common_vertex (hx c) he')
  let := Fintype.ofFinite ↥A
  let := Fintype.ofFinite ↥(M.vertsᶜ)
  have hcard := Nat.card_le_card_of_injective f hf_inj
  rwa [Nat.card_eq_fintype_card (α := ↥A ⊕ ↥(M.vertsᶜ)), Fintype.card_sum,
    Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, Nat.card_coe_set_eq] at hcard

/-- Keep exactly the matching edges with both endpoints in the original graph. -/
private def retainOriginal {H : SimpleGraph V} (M : (addUniversal H W).Subgraph) : H.Subgraph where
  verts := {x | ∃ y : V, M.Adj (.inl x) (.inl y)}
  Adj x y := M.Adj (.inl x) (.inl y)
  adj_sub h := M.adj_sub h
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h => M.adj_symm h⟩

private theorem retainOriginal_isMatching {H : SimpleGraph V}
    {M : (addUniversal H W).Subgraph} (hM : M.IsMatching) :
    (retainOriginal M).IsMatching := by
  intro x hx
  obtain ⟨y, hxy⟩ := hx
  exact ⟨y, hxy, fun z hxz => Sum.inl.inj (hM.eq_of_adj_left hxz hxy)⟩

/-- A perfect matching of the enlargement leaves at most one original vertex
unmatched per added vertex after all edges touching added vertices are discarded. -/
private theorem retainOriginal_exposed_le [Finite V] [Finite W] {H : SimpleGraph V}
    {M : (addUniversal H W).Subgraph} (hM : M.IsPerfectMatching) :
    (retainOriginal M).vertsᶜ.ncard ≤ Nat.card W := by
  classical
  have hpartner (x : ↥((retainOriginal M).vertsᶜ)) : ∃ w : W, M.Adj (.inl x.val) (.inr w) := by
    obtain ⟨y, hx, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM) (.inl x.val)
    cases y with
    | inl y => exact (x.property ⟨y, hx⟩).elim
    | inr w => exact ⟨w, hx⟩
  choose f hf using hpartner
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_le_card_of_injective f
  intro x y e
  have hy := hf y
  rw [← e] at hy
  exact Subtype.ext (Sum.inl.inj (hM.1.eq_of_adj_right (hf x) hy))

/-- A maximum matching of size `k` rules out a perfect matching after adjoining
`card V - 2*k - 2` universal vertices. -/
private theorem no_perfect_add_deficiency_sub_two [Fintype V] (H : SimpleGraph V) {k : ℕ}
    (hmax : ∀ N : H.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ k)
    (hd : 2 ≤ Fintype.card V - 2 * k) :
    ¬ ∃ M : (addUniversal H (Fin (Fintype.card V - 2 * k - 2))).Subgraph,
      M.IsPerfectMatching := by
  rintro ⟨M, hM⟩
  have hbound := hmax (retainOriginal M) (retainOriginal_isMatching hM.1)
  have hsize := matching_verts_ncard (retainOriginal_isMatching hM.1)
  have hexposed := retainOriginal_exposed_le hM
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hexposed
  have hpartition := Set.ncard_add_ncard_compl (retainOriginal M).verts
  rw [Nat.card_eq_fintype_card] at hpartition
  omega

/-- Every finite simple graph has a deletion set attaining the exact
odd-component count for a maximum matching. -/
theorem exists_tight_odd_components [Fintype V] (H : SimpleGraph V) {k : ℕ}
    (M : H.Subgraph) (hM : M.IsMatching) (hk : M.edgeSet.ncard = k)
    (hmax : ∀ N : H.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ k) :
    ∃ A : Set V, ((⊤ : H.Subgraph).deleteVerts A).coe.oddComponents.ncard =
      A.ncard + (Fintype.card V - 2 * k) := by
  classical
  let d := Fintype.card V - 2 * k
  have hMpartition := Set.ncard_add_ncard_compl M.verts
  rw [Nat.card_eq_fintype_card, matching_verts_ncard hM, hk] at hMpartition
  have hfree : M.vertsᶜ.ncard = d := by dsimp [d]; omega
  have hupper (A : Set V) : (delete H A).coe.oddComponents.ncard ≤ A.ncard + d := by
    simpa only [hfree] using odd_ncard_le_delete_add_exposed hM A
  by_cases hsmall : d < 2
  · refine ⟨∅, ?_⟩
    have hbound := hupper ∅
    have hparity := odd_ncard_delete H ∅
    simp only [Set.compl_empty, Set.ncard_univ, Nat.card_eq_fintype_card,
      Nat.odd_iff] at hparity
    change (delete H ∅).coe.oddComponents.ncard = (∅ : Set V).ncard + d
    simp only [Set.ncard_empty, zero_add] at hbound ⊢
    dsimp [d] at hsmall hbound ⊢
    omega
  have hd : 2 ≤ d := by omega
  let W := Fin (d - 2)
  have hw : Fintype.card W = d - 2 := Fintype.card_fin _
  have hp : ¬ ∃ N : (addUniversal H W).Subgraph, N.IsPerfectMatching :=
    no_perfect_add_deficiency_sub_two H hmax hd
  have heven : Even (Nat.card (V ⊕ W)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, hw]
    refine even_iff_exists_two_mul.mpr ⟨Fintype.card V - k - 1, ?_⟩
    dsimp [d]
    omega
  have hno : ¬ ∀ B, ¬ (addUniversal H W).IsTutteViolator B :=
    mt SimpleGraph.tutte.mpr hp
  push Not at hno
  obtain ⟨B, hB⟩ := hno
  have hall := all_added_mem_violator H heven hB
  let A : Set V := Sum.inl ⁻¹' B
  have hcount := odd_ncard_iso (deleteIso H B hall)
  have hBcard := ncard_of_all_added_mem B hall
  rw [Nat.card_eq_fintype_card, hw] at hBcard
  have hstrict : A.ncard + (d - 2) < (delete H A).coe.oddComponents.ncard := by
    rw [hcount, ← hBcard]
    exact hB
  have hparity := odd_ncard_delete H A
  simp only [Nat.odd_iff] at hparity
  have hA := Set.ncard_add_ncard_compl A
  rw [Nat.card_eq_fintype_card] at hA
  have hlower : A.ncard + d ≤ (delete H A).coe.oddComponents.ncard := by
    have hd' : Fintype.card V = 2 * k + d := by dsimp [d]; omega
    omega
  exact ⟨A, le_antisymm (hupper A) hlower⟩

end Tutte

section Exposure

variable {V : Type u} {H : SimpleGraph V} {A : Set V} {M : H.Subgraph}

private abbrev Remaining (H : SimpleGraph V) (A : Set V) := (delete H A).verts

private abbrev Component (H : SimpleGraph V) (A : Set V) := (delete H A).coe.ConnectedComponent

private abbrev OddComponent (H : SimpleGraph V) (A : Set V) := (delete H A).coe.oddComponents

private theorem mem_remaining {x : V} : x ∈ Remaining H A ↔ x ∉ A := by
  simp

private theorem remaining_adj (x y : Remaining H A) :
    (delete H A).coe.Adj x y ↔ H.Adj x.val y.val := by
  simp [Subgraph.coe_adj, mem_remaining.mp x.property, mem_remaining.mp y.property]

/-- Equality in the odd-component bound for this matching. -/
private def Tight (A : Set V) (M : H.Subgraph) : Prop :=
  (delete H A).coe.oddComponents.ncard = A.ncard + M.vertsᶜ.ncard

/-- A remaining vertex accounts for its partner in the deletion set,
or for itself when it is exposed. -/
private def AccountsFor (M : H.Subgraph) (x : Remaining H A) :
    (↥A ⊕ ↥(M.vertsᶜ)) → Prop
  | .inl a => M.Adj x.val a.val
  | .inr z => x.val = z.val

/-- A component accounts for a vertex via one of its own vertices. -/
private def ComponentWitness (M : H.Subgraph) (c : Component H A)
    (t : ↥A ⊕ ↥(M.vertsᶜ)) : Prop :=
  ∃ x : Remaining H A, x ∈ c.supp ∧ AccountsFor M x t

private theorem accountsFor_vertex_eq (hM : M.IsMatching) {x y : Remaining H A}
    {t : ↥A ⊕ ↥(M.vertsᶜ)} (hx : AccountsFor M x t) (hy : AccountsFor M y t) : x = y := by
  cases t with
  | inl a => exact Subtype.ext (hM.eq_of_adj_right hx hy)
  | inr z =>
    change x.val = z.val at hx
    change y.val = z.val at hy
    exact Subtype.ext (hx.trans hy.symm)

private theorem componentWitness_component_unique (hM : M.IsMatching)
    {c d : Component H A} {t : ↥A ⊕ ↥(M.vertsᶜ)}
    (hc : ComponentWitness M c t) (hd : ComponentWitness M d t) : c = d := by
  obtain ⟨x, hx, hxt⟩ := hc
  obtain ⟨y, hy, hyt⟩ := hd
  have hxy := accountsFor_vertex_eq hM hxt hyt
  exact ConnectedComponent.eq_of_common_vertex hx (hxy.symm ▸ hy)

/-- A remaining vertex is exceptional if it is exposed or matched to the deletion set. -/
private def Exceptional (M : H.Subgraph) (x : Remaining H A) : Prop :=
  x.val ∉ M.verts ∨ ∃ a ∈ A, M.Adj x.val a

private theorem exceptional_iff_accountsFor {x : Remaining H A} :
    Exceptional M x ↔ ∃ t, AccountsFor M x t := by
  constructor
  · rintro (h | ⟨a, ha, hxa⟩)
    · exact ⟨.inr ⟨x.val, h⟩, rfl⟩
    · exact ⟨.inl ⟨a, ha⟩, hxa⟩
  · rintro ⟨a | z, h⟩
    · exact Or.inr ⟨a.val, a.property, h⟩
    · exact Or.inl (h.symm ▸ z.property)

/-- Every nonexceptional vertex is matched within its component. -/
private theorem internal_partner (hM : M.IsMatching) {c : Component H A} {x : Remaining H A}
    (hx : x ∈ c.supp) (hn : ¬ Exceptional M x) :
    ∃ y : Remaining H A, y ∈ c.supp ∧ M.Adj x.val y.val := by
  classical
  have hm : x.val ∈ M.verts := Classical.byContradiction fun h => hn (.inl h)
  obtain ⟨y, hxy, _⟩ := hM hm
  have hy : y ∉ A := fun ha => hn (.inr ⟨y, ha, hxy⟩)
  let y' : Remaining H A := ⟨y, mem_remaining.mpr hy⟩
  exact ⟨y', (c.mem_supp_congr_adj ((remaining_adj x y').mpr hxy.adj_sub)).mp hx, hxy⟩

private theorem odd_has_componentWitness [Finite V] (hM : M.IsMatching)
    (c : OddComponent H A) : ∃ t, ComponentWitness M c.val t := by
  classical
  by_contra hnone
  let S : Set V := Subtype.val '' c.val.supp
  have hRestriction : (M.induce S).IsMatching := by
    rintro x ⟨x', hx', rfl⟩
    have hn : ¬ Exceptional M x' := by
      intro he
      obtain ⟨t, ht⟩ := exceptional_iff_accountsFor.mp he
      exact hnone ⟨t, x', hx', ht⟩
    obtain ⟨y, hy, hxy⟩ := internal_partner hM hx' hn
    exact ⟨y.val, ⟨⟨x', hx', rfl⟩, ⟨y, hy, rfl⟩, hxy⟩,
      fun z hz => hM.eq_of_adj_left hz.2.2 hxy⟩
  have hcount := matching_verts_ncard hRestriction
  change S.ncard = _ at hcount
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hcount
  exact (Nat.not_even_iff_odd.mpr c.property) (even_iff_exists_two_mul.mpr ⟨_, hcount⟩)

/-- At equality, the full incidence relation is the graph of a bijection.
Each odd component accounts for exactly one deleted or exposed vertex,
and all those vertices are accounted for. -/
private theorem tight_componentWitness_equiv [Finite V] (hM : M.IsMatching) (ht : Tight A M) :
    ∃ e : OddComponent H A ≃ (↥A ⊕ ↥(M.vertsᶜ)),
      ∀ c t, ComponentWitness M c.val t ↔ e c = t := by
  classical
  choose f hf using fun c : OddComponent H A => odd_has_componentWitness hM c
  have hinj : Function.Injective f := by
    intro c d hcd
    exact Subtype.ext (componentWitness_component_unique hM (hf c) (hcd ▸ hf d))
  let := Fintype.ofFinite ↥A
  let := Fintype.ofFinite ↥(M.vertsᶜ)
  have hcard : Nat.card (OddComponent H A) = Nat.card (↥A ⊕ ↥(M.vertsᶜ)) := by
    rwa [Nat.card_eq_fintype_card (α := ↥A ⊕ ↥(M.vertsᶜ)), Fintype.card_sum,
      Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, Nat.card_coe_set_eq]
  have hbij := (Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  refine ⟨Equiv.ofBijective f hbij, fun c t => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨d, rfl⟩ := hbij.surjective t
    exact congrArg f (Subtype.ext (componentWitness_component_unique hM h (hf d)))
  · change f c = t → ComponentWitness M c.val t
    rintro rfl
    exact hf c

private theorem componentWitness_is_odd [Finite V] (hM : M.IsMatching) (ht : Tight A M)
    {c : Component H A} {t : ↥A ⊕ ↥(M.vertsᶜ)}
    (h : ComponentWitness M c t) : Odd c.supp.ncard := by
  obtain ⟨e, he⟩ := tight_componentWitness_equiv hM ht
  let d := e.symm t
  have hd : ComponentWitness M d.val t := (he _ _).mpr (e.apply_symm_apply t)
  have hcd := componentWitness_component_unique hM h hd
  exact hcd ▸ d.property

private theorem tight_witnesses_eq [Finite V] (hM : M.IsMatching) (ht : Tight A M)
    {c : Component H A} {s t : ↥A ⊕ ↥(M.vertsᶜ)}
    (hs : ComponentWitness M c s) (ht' : ComponentWitness M c t) : s = t := by
  let d : OddComponent H A := ⟨c, componentWitness_is_odd hM ht hs⟩
  obtain ⟨e, he⟩ := tight_componentWitness_equiv hM ht
  exact ((he d s).mp hs).symm.trans ((he d t).mp ht')

/-- Every deleted vertex is matched to a remaining vertex in an odd component.
The assignment of these components is injective. -/
private theorem tight_cross_embedding [Finite V] (hM : M.IsMatching) (ht : Tight A M) :
    ∃ f : ↥A ↪ OddComponent H A,
      ∀ a, ∃ x : Remaining H A, x ∈ (f a).val.supp ∧ M.Adj a.val x.val := by
  obtain ⟨e, he⟩ := tight_componentWitness_equiv hM ht
  let f : ↥A ↪ OddComponent H A :=
    ⟨fun a => e.symm (.inl a), fun _ _ h => Sum.inl.inj (e.symm.injective h)⟩
  refine ⟨f, fun a => ?_⟩
  have hw := (he (f a) (.inl a)).mpr (e.apply_symm_apply (.inl a))
  obtain ⟨x, hx, hxa⟩ := hw
  exact ⟨x, hx, M.adj_symm hxa⟩

/-- An exceptional vertex belongs to an odd component. -/
private theorem tight_exceptional_is_odd [Finite V] (hM : M.IsMatching) (ht : Tight A M)
    {c : Component H A} {x : Remaining H A} (hx : x ∈ c.supp) (hex : Exceptional M x) :
    Odd c.supp.ncard := by
  obtain ⟨t, hxt⟩ := exceptional_iff_accountsFor.mp hex
  exact componentWitness_is_odd hM ht ⟨x, hx, hxt⟩

/-- A component contains at most one exceptional vertex. -/
private theorem tight_exceptional_unique [Finite V] (hM : M.IsMatching) (ht : Tight A M)
    {c : Component H A} {x y : Remaining H A}
    (hx : x ∈ c.supp) (hy : y ∈ c.supp)
    (hxe : Exceptional M x) (hye : Exceptional M y) : x = y := by
  obtain ⟨s, hxs⟩ := exceptional_iff_accountsFor.mp hxe
  obtain ⟨t, hyt⟩ := exceptional_iff_accountsFor.mp hye
  have hst := tight_witnesses_eq hM ht (c := c) ⟨x, hx, hxs⟩ ⟨y, hy, hyt⟩
  exact accountsFor_vertex_eq hM hxs (hst.symm ▸ hyt)

/-- An odd component has exactly one exceptional vertex. -/
private theorem tight_odd_exceptional [Finite V] (hM : M.IsMatching) (ht : Tight A M)
    (c : OddComponent H A) : ∃! x : Remaining H A, x ∈ c.val.supp ∧ Exceptional M x := by
  obtain ⟨t, x, hx, hxt⟩ := odd_has_componentWitness hM c
  have he := exceptional_iff_accountsFor.mpr ⟨t, hxt⟩
  exact ⟨x, ⟨hx, he⟩, fun _ hy => tight_exceptional_unique hM ht hy.1 hx hy.2 he⟩

/-- Every vertex of an even component has an internal matching partner. -/
private theorem tight_even_internal [Finite V] (hM : M.IsMatching) (ht : Tight A M)
    {c : Component H A} (hc : Even c.supp.ncard) {x : Remaining H A} (hx : x ∈ c.supp) :
    ∃ y : Remaining H A, y ∈ c.supp ∧ M.Adj x.val y.val :=
  internal_partner hM hx fun he => (Nat.not_odd_iff_even.mpr hc) (tight_exceptional_is_odd hM ht hx he)

/-- In a tight odd component, removing its exceptional vertex leaves
a matching of the other vertices using only internal edges. -/
private theorem tight_odd_internal [Finite V] (hM : M.IsMatching) (ht : Tight A M)
    (c : OddComponent H A) :
    ∃ z : Remaining H A, z ∈ c.val.supp ∧ Exceptional M z ∧
      ∀ x : Remaining H A, x ∈ c.val.supp → x ≠ z →
        ∃ y : Remaining H A, y ∈ c.val.supp ∧ y ≠ z ∧ M.Adj x.val y.val := by
  obtain ⟨z, ⟨hz, hze⟩, huniq⟩ := tight_odd_exceptional hM ht c
  refine ⟨z, hz, hze, fun x hx hne => ?_⟩
  obtain ⟨y, hy, hxy⟩ := internal_partner hM hx (fun he => hne (huniq x ⟨hx, he⟩))
  refine ⟨y, hy, ?_, hxy⟩
  rintro rfl
  rcases hze with he | ⟨a, ha, hza⟩
  · exact he (M.edge_vert hxy.symm)
  · exact (mem_remaining.mp x.property) ((hM.eq_of_adj_left hxy.symm hza).symm ▸ ha)

/-- A nonsingleton component has an internal matching edge at equality. -/
private theorem tight_internal_edge [Finite V] (hM : M.IsMatching) (ht : Tight A M)
    (c : Component H A) (hc : 1 < c.supp.ncard) :
    ∃ x y : Remaining H A, x ∈ c.supp ∧ y ∈ c.supp ∧ M.Adj x.val y.val := by
  rcases Nat.even_or_odd c.supp.ncard with he | ho
  · obtain ⟨x, hx⟩ := c.nonempty_supp
    obtain ⟨y, hy, hxy⟩ := tight_even_internal hM ht he hx
    exact ⟨x, y, hx, hy, hxy⟩
  · obtain ⟨z, _, _, h⟩ := tight_odd_internal hM ht ⟨c, ho⟩
    obtain ⟨x, hx, hxz⟩ := Set.exists_ne_of_one_lt_ncard hc z
    obtain ⟨y, hy, _, hxy⟩ := h x hx hxz
    exact ⟨x, y, hx, hy, hxy⟩

/-- A deletion set with the tight count at matching size `k` works for
every matching of that size. -/
private theorem tight_of_size [Fintype V] (hM : M.IsMatching) {k : ℕ} (hk : M.edgeSet.ncard = k)
    (hA : (delete H A).coe.oddComponents.ncard = A.ncard + (Fintype.card V - 2 * k)) :
    Tight A M := by
  have hpart := Set.ncard_add_ncard_compl M.verts
  rw [Nat.card_eq_fintype_card, matching_verts_ncard hM, hk] at hpart
  have hfree : M.vertsᶜ.ncard = Fintype.card V - 2 * k := by omega
  unfold Tight
  rw [hfree]
  exact hA

private theorem deleteVerts_matching (hM : M.IsMatching)
    (hclosed : ∀ ⦃x y⦄, M.Adj x y → y ∈ T → x ∈ T) :
    (M.deleteVerts T).IsMatching := by
  intro x hx
  change x ∈ M.verts ∧ x ∉ T at hx
  obtain ⟨y, hxy, huniq⟩ := hM hx.1
  exact ⟨y, Subgraph.deleteVerts_adj.mpr
    ⟨hx.1, hx.2, M.edge_vert hxy.symm, fun hy => hx.2 (hclosed hxy hy), hxy⟩,
    fun z hz => huniq z (Subgraph.deleteVerts_adj.mp hz).2.2.2.2⟩

private theorem delete_matching_edge [Finite V] (hM : M.IsMatching) {x y : V}
    (hxy : M.Adj x y) (hT : M.verts ∩ T = ({x, y} : Set V)) :
    (M.deleteVerts T).IsMatching ∧
      (M.deleteVerts T).edgeSet.ncard + 1 = M.edgeSet.ncard := by
  have hclosed : ∀ ⦃u v⦄, M.Adj u v → v ∈ T → u ∈ T := by
    intro u v huv hv
    have hv' : v ∈ ({x, y} : Set V) := hT ▸ (show v ∈ M.verts ∩ T from ⟨M.edge_vert huv.symm, hv⟩)
    rcases Set.mem_insert_iff.mp hv' with rfl | hv'
    · have hEq := hM.eq_of_adj_right huv hxy.symm
      subst u
      exact ((Set.ext_iff.mp hT y).mpr (by simp)).2
    · have hvy : v = y := hv'
      subst v
      have hEq := hM.eq_of_adj_right huv hxy
      subst u
      exact ((Set.ext_iff.mp hT x).mpr (by simp)).2
  have hR := deleteVerts_matching hM hclosed
  refine ⟨hR, ?_⟩
  have hsub : ({x, y} : Set V) ⊆ M.verts := fun z hz => ((Set.ext_iff.mp hT z).mpr hz).1
  have hdiff : (M.deleteVerts T).verts = M.verts \ ({x, y} : Set V) := by
    ext z
    rw [Subgraph.deleteVerts_verts, Set.mem_sdiff, Set.mem_sdiff, ← hT, Set.mem_inter_iff]
    tauto
  have hcount := Set.ncard_sdiff_add_ncard_of_subset hsub
  rw [← hdiff, matching_verts_ncard hR, Set.ncard_pair hxy.ne, matching_verts_ncard hM] at hcount
  omega

/-- Deleting the endpoints of a matching edge loses exactly one matching edge. -/
private theorem delete_pair [Finite V] (hM : M.IsMatching) {x y : V} (hxy : M.Adj x y) :
    (M.deleteVerts ({x, y} : Set V)).IsMatching ∧
      (M.deleteVerts ({x, y} : Set V)).edgeSet.ncard + 1 = M.edgeSet.ncard := by
  apply delete_matching_edge hM hxy
  apply Set.inter_eq_right.mpr
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact M.edge_vert hxy
  · have hzy : z = y := hz
    subst z
    exact M.edge_vert hxy.symm

/-- Deleting those endpoints and an exposed vertex still loses exactly one edge. -/
private theorem delete_triple [Finite V] (hM : M.IsMatching) {z x y : V}
    (hz : z ∉ M.verts) (hxy : M.Adj x y) :
    (M.deleteVerts ({z, x, y} : Set V)).IsMatching ∧
      (M.deleteVerts ({z, x, y} : Set V)).edgeSet.ncard + 1 = M.edgeSet.ncard := by
  apply delete_matching_edge hM hxy
  ext v
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, rfl | hv'⟩
    · exact (hz hv).elim
    · exact hv'
  · rintro (rfl | rfl)
    · exact ⟨M.edge_vert hxy, Or.inr (Or.inl rfl)⟩
    · exact ⟨M.edge_vert hxy.symm, Or.inr (Or.inr rfl)⟩

/-- The matching implication at level `r`. If deleting `r+1` vertices retains
a matching of size at least `k-1`, a size-`k` matching exposes at least `r`
of the deleted vertices simultaneously. -/
def SimultaneousExposure (H : SimpleGraph V) (k r : ℕ) : Prop :=
  ∀ T : Set V, T.ncard = r + 1 →
    (∃ N : H.Subgraph, N.IsMatching ∧ N.verts ⊆ Tᶜ ∧ k ≤ N.edgeSet.ncard + 1) →
    ∃ N : H.Subgraph, N.IsMatching ∧ N.edgeSet.ncard = k ∧ r ≤ (T \ N.verts).ncard

/-- One additional vertex turns the pair test into the triple test. -/
private theorem pair_exposure_of_triple [Fintype V] {k : ℕ}
    (hn : 2 * k + 1 ≤ Fintype.card V)
    (hmax : ∀ N : H.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ k)
    (htriple : SimultaneousExposure H k 2) : SimultaneousExposure H k 1 := by
  intro T hT
  rintro ⟨N, hN, hsub, hcount⟩
  have hle := hmax N hN
  by_cases hNk : N.edgeSet.ncard = k
  · refine ⟨N, hN, hNk, ?_⟩
    have hdiff : T \ N.verts = T :=
      sdiff_eq_left.mpr (Set.disjoint_left.mpr fun _ hx hy => hsub hy hx)
    rw [hdiff, hT]
    decide
  · have hverts := matching_verts_ncard hN
    have hunion := Set.ncard_union_le T N.verts
    have huniv : (Set.univ : Set V).ncard = Fintype.card V := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    obtain ⟨z, -, hz⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard
      (show (T ∪ N.verts).ncard < (Set.univ : Set V).ncard by omega)
    have hzT : z ∉ T := fun hzT => hz (Or.inl hzT)
    have hzN : z ∉ N.verts := fun hzN => hz (Or.inr hzN)
    have hNsub : N.verts ⊆ (insert z T)ᶜ := by
      intro v hv hmem
      rcases Set.mem_insert_iff.mp hmem with rfl | hvT
      · exact hzN hv
      · exact hsub hv hvT
    obtain ⟨P, hP, hPk, hexposed⟩ := htriple (insert z T)
      (by rw [Set.ncard_insert_of_notMem hzT, hT])
      ⟨N, hN, hNsub, hcount⟩
    refine ⟨P, hP, hPk, ?_⟩
    have hincl : insert z T \ P.verts ⊆ insert z (T \ P.verts) := by
      rintro v ⟨hv, hvP⟩
      rcases Set.mem_insert_iff.mp hv with rfl | hvT
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨hvT, hvP⟩
    have hbound := (Set.ncard_le_ncard hincl).trans (Set.ncard_insert_le z (T \ P.verts))
    omega

private theorem deleteVerts_subset_compl (M : H.Subgraph) (T : Set V) :
    (M.deleteVerts T).verts ⊆ Tᶜ :=
  fun _ hx => hx.2

private theorem exposed_on_pair [Finite V] {k : ℕ} (hlevel : SimultaneousExposure H k 1)
    (hM : M.IsMatching) (hk : M.edgeSet.ncard = k) {x y : V} (hxy : M.Adj x y) :
    ∃ N : H.Subgraph, N.IsMatching ∧ N.edgeSet.ncard = k ∧ (x ∉ N.verts ∨ y ∉ N.verts) := by
  obtain ⟨hR, hcount⟩ := delete_pair hM hxy
  obtain ⟨N, hN, hNk, hExp⟩ := hlevel {x, y} (Set.ncard_pair hxy.ne)
    ⟨M.deleteVerts {x, y}, hR, deleteVerts_subset_compl _ _, (hcount.trans hk).ge⟩
  obtain ⟨z, hz⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (({x, y} : Set V) \ N.verts).ncard from hExp)
  refine ⟨N, hN, hNk, ?_⟩
  rcases Set.mem_insert_iff.mp hz.1 with rfl | hz'
  · exact .inl hz.2
  · have hzy : z = y := hz'
    exact .inr (hzy ▸ hz.2)

private theorem exposed_on_triple [Finite V] {k : ℕ} (hlevel : SimultaneousExposure H k 2)
    (hM : M.IsMatching) (hk : M.edgeSet.ncard = k) {z x y : V} (hz : z ∉ M.verts)
    (hxy : M.Adj x y) :
    ∃ N : H.Subgraph, N.IsMatching ∧ N.edgeSet.ncard = k ∧
      2 ≤ (({z, x, y} : Set V) \ N.verts).ncard := by
  obtain ⟨hR, hcount⟩ := delete_triple hM hz hxy
  have hzxy : z ∉ ({x, y} : Set V) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact hz (M.edge_vert hxy)
    · exact hz (M.edge_vert hxy.symm)
  apply hlevel {z, x, y} (by rw [Set.ncard_insert_of_notMem hzxy, Set.ncard_pair hxy.ne])
  exact ⟨M.deleteVerts {z, x, y}, hR, deleteVerts_subset_compl _ _, (hcount.trans hk).ge⟩

/-- At most one vertex of any subset of a component can be exposed. -/
private theorem tight_exposed_ncard_le_one [Finite V] (hM : M.IsMatching) (ht : Tight A M)
    (c : Component H A) (hT : T ⊆ Subtype.val '' c.supp) :
    (T \ M.verts).ncard ≤ 1 := by
  apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
  intro x y hx hy
  obtain ⟨x', hx', rfl⟩ := hT hx.1
  obtain ⟨y', hy', rfl⟩ := hT hy.1
  exact congrArg Subtype.val (tight_exceptional_unique hM ht hx' hy' (.inl hx.2) (.inl hy.2))

/-- The level-one and level-two exposure implications force every component
of the tight deletion graph to have a singleton support. -/
private theorem components_subsingleton_of_exposure [Fintype V] {k : ℕ}
    (hM : M.IsMatching) (hk : M.edgeSet.ncard = k)
    (hA : (delete H A).coe.oddComponents.ncard = A.ncard + (Fintype.card V - 2 * k))
    (h1 : SimultaneousExposure H k 1) (h2 : SimultaneousExposure H k 2) :
    ∀ c : Component H A, c.supp.Subsingleton := by
  classical
  intro c
  apply Set.ncard_le_one_iff_subsingleton.mp
  by_contra h
  have hc : 1 < c.supp.ncard := Nat.lt_of_not_ge h
  obtain ⟨x, y, hx, hy, hxy⟩ := tight_internal_edge hM (tight_of_size hM hk hA) c hc
  obtain ⟨N, hN, hNk, hfree⟩ := exposed_on_pair h1 hM hk hxy
  have hzEx : ∃ z : Remaining H A, z ∈ c.supp ∧ z.val ∉ N.verts := by
    rcases hfree with hfx | hfy
    · exact ⟨x, hx, hfx⟩
    · exact ⟨y, hy, hfy⟩
  obtain ⟨z, hz, hzf⟩ := hzEx
  have htN := tight_of_size hN hNk hA
  obtain ⟨u, hu, huz⟩ := Set.exists_ne_of_one_lt_ncard hc z
  obtain ⟨v, hv, huv⟩ := internal_partner hN hu
    (fun he => huz (tight_exceptional_unique hN htN hu hz he (.inl hzf)))
  obtain ⟨P, hP, hPk, hExp⟩ := exposed_on_triple h2 hN hNk hzf huv
  have hsub : ({z.val, u.val, v.val} : Set V) ⊆ Subtype.val '' c.supp := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨z, hz, rfl⟩
    · exact ⟨u, hu, rfl⟩
    · exact ⟨v, hv, rfl⟩
  have hle := tight_exposed_ncard_le_one hP (tight_of_size hP hPk hA) c hsub
  omega

private theorem singleton_components_indep
    (hs : ∀ c : Component H A, c.supp.Subsingleton) : H.IsIndepSet Aᶜ := by
  intro x hx y hy hne hxy
  let x' : Remaining H A := ⟨x, mem_remaining.mpr hx⟩
  let y' : Remaining H A := ⟨y, mem_remaining.mpr hy⟩
  let c : Component H A := (delete H A).coe.connectedComponentMk x'
  have hx' : x' ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
  have hy' : y' ∈ c.supp := (c.mem_supp_congr_adj ((remaining_adj x' y').mpr hxy)).mp hx'
  exact hne (congrArg Subtype.val (hs c hx' hy'))

private theorem singleton_components_barrier_card [Finite V] (hM : M.IsMatching) (ht : Tight A M)
    (hs : ∀ c : Component H A, c.supp.Subsingleton) : A.ncard = M.edgeSet.ncard := by
  have ho (c : Component H A) : Odd c.supp.ncard := by
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hsingleton : c.supp = {x} := by
      ext y
      exact ⟨fun hy => hs c hy hx, fun hy => (Set.mem_singleton_iff.mp hy).symm ▸ hx⟩
    simp [hsingleton]
  let f (x : Remaining H A) : OddComponent H A :=
    ⟨(delete H A).coe.connectedComponentMk x, ho _⟩
  have hi : Function.Injective f := by
    intro x y h
    have hcomp : (delete H A).coe.connectedComponentMk x =
        (delete H A).coe.connectedComponentMk y := congrArg Subtype.val h
    exact hs _ (ConnectedComponent.connectedComponentMk_mem (v := x))
      (hcomp.symm ▸ ConnectedComponent.connectedComponentMk_mem (v := y))
  have hj : Function.Surjective f := by
    intro c
    obtain ⟨x, hx⟩ := c.val.nonempty_supp
    exact ⟨x, Subtype.ext ((ConnectedComponent.mem_supp_iff c.val x).mp hx)⟩
  have hcard := Nat.card_eq_of_bijective f ⟨hi, hj⟩
  have hrem : Remaining H A = Aᶜ := Set.ext fun _ => mem_remaining
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hrem] at hcard
  have hcount' : Aᶜ.ncard = A.ncard + M.vertsᶜ.ncard := hcard.trans ht
  have hA := Set.ncard_add_ncard_compl A
  have hMpart := Set.ncard_add_ncard_compl M.verts
  rw [matching_verts_ncard hM] at hMpart
  omega

/-- In an independent complement of a tight deletion set, each matching edge
has one endpoint in the deletion set and the other outside it. -/
private theorem tight_matching_adj_crosses [Finite V] (hM : M.IsMatching) (ht : Tight A M)
    (hind : H.IsIndepSet Aᶜ) {x y : V} (hxy : M.Adj x y) : x ∈ A ↔ y ∉ A := by
  obtain ⟨f, hf⟩ := tight_cross_embedding hM ht
  constructor
  · intro hx
    obtain ⟨z, _, hxz⟩ := hf ⟨x, hx⟩
    exact (hM.eq_of_adj_left hxy hxz).symm ▸ mem_remaining.mp z.property
  · intro hy
    by_contra hx
    exact hind hx hy hxy.ne hxy.adj_sub

/-- The matching-side structure from triple exposure and deficiency
at least two. The same deletion set is tight for every maximum matching. -/
theorem exists_barrier_of_exposure [Fintype V] {k : ℕ}
    (M : H.Subgraph) (hM : M.IsMatching) (hk : M.edgeSet.ncard = k)
    (hmax : ∀ N : H.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ k)
    (hd : 2 ≤ Fintype.card V - 2 * k)
    (h2 : SimultaneousExposure H k 2) :
    ∃ A : Set V, A.ncard = k ∧ H.IsIndepSet Aᶜ ∧
      ∀ N : H.Subgraph, N.IsMatching → N.edgeSet.ncard = k →
        A ⊆ N.verts ∧ ∀ ⦃x y : V⦄, N.Adj x y → (x ∈ A ↔ y ∉ A) := by
  obtain ⟨A, hA⟩ := exists_tight_odd_components H M hM hk hmax
  have h1 := pair_exposure_of_triple (by omega) hmax h2
  have hs := components_subsingleton_of_exposure hM hk hA h1 h2
  have hsize := (singleton_components_barrier_card hM (tight_of_size hM hk hA) hs).trans hk
  have hind := singleton_components_indep hs
  refine ⟨A, hsize, hind, ?_⟩
  intro N hN hNk
  have ht := tight_of_size hN hNk hA
  obtain ⟨f, hf⟩ := tight_cross_embedding hN ht
  refine ⟨?_, fun _ _ hxy => tight_matching_adj_crosses hN ht hind hxy⟩
  intro x hx
  obtain ⟨z, _, hxz⟩ := hf ⟨x, hx⟩
  exact N.edge_vert hxz

end Exposure

end D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure
