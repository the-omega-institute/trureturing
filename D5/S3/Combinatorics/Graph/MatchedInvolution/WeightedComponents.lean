/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/WeightedComponents
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: none
   digest: Connected-component multiplicities preserve edge and vertex weights and encode the parity condition for edge-moving involutions. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.ComponentAssembly

namespace AndresRezan
open SimpleGraph
open scoped BigOperators
open private familyGraph componentFamilyIso componentMapIso from D5.S3.Combinatorics.Graph.MatchedInvolution.MatchedInvolutions

variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}

omit [Fintype V] in
private theorem component_support (h : G.support = Set.univ) (c : G.ConnectedComponent) :
    c.toSimpleGraph.support = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  have hv : v.val ∈ G.support := by rw [h]; trivial
  obtain ⟨w, hw⟩ := hv
  exact ⟨⟨w, c.mem_supp_of_adj_mem_supp v.property hw⟩, hw⟩

private theorem component_edges_le (c : G.ConnectedComponent) :
    Nat.card c.toSimpleGraph.edgeSet ≤ Nat.card G.edgeSet := by
  let i : c.toSimpleGraph ↪g G :=
    ⟨Function.Embedding.subtype _, Iff.rfl⟩
  exact Nat.card_le_card_of_injective i.mapEdgeSet i.mapEdgeSet.injective

noncomputable local instance (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite _

noncomputable def componentType (hs : G.support = Set.univ) (he : Nat.card G.edgeSet ≤ d)
    (c : G.ConnectedComponent) : ConnectedTypes d :=
  ConnectedTypes.ofGraph c.toSimpleGraph c.connected_toSimpleGraph (component_support hs c)
    ((component_edges_le c).trans he)

noncomputable def multiplicities (hs : G.support = Set.univ) (he : Nat.card G.edgeSet ≤ d)
    (t : ConnectedTypes d) : ℕ :=
  Nat.card {c : G.ConnectedComponent // componentType hs he c = t}

theorem componentMultiplicity_eq (hs : G.support = Set.univ) (he : Nat.card G.edgeSet ≤ d)
    (c : G.ConnectedComponent) :
    multiplicities hs he (componentType hs he c) = componentMultiplicity c := by
  unfold multiplicities componentMultiplicity
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun c' ↦
    ConnectedTypes.ofGraph_eq_iff (G := c'.toSimpleGraph) (H := c.toSimpleGraph) _ _ _ _ _ _))

theorem multiplicities_iso (i : G ≃g H)
    (hG : G.support = Set.univ) (eG : Nat.card G.edgeSet ≤ d)
    (hH : H.support = Set.univ) (eH : Nat.card H.edgeSet ≤ d) :
    multiplicities hG eG = multiplicities hH eH := by
  funext t
  unfold multiplicities
  apply Nat.card_congr (Equiv.subtypeEquiv i.connectedComponentEquiv ?_)
  intro c
  have h : componentType hG eG c = componentType hH eH (i.connectedComponentEquiv c) :=
    (ConnectedTypes.ofGraph_eq_iff _ _ _ _ _ _).mpr ⟨componentMapIso i c⟩
  rw [h]

/-- Types with no local witness must occur in pairs. -/
def Allowed (m : ConnectedTypes d → ℕ) : Prop :=
  ∀ t, Odd (m t) → t.localWitness

theorem allowed_iff_hasEdgeFree (hs : G.support = Set.univ) (he : Nat.card G.edgeSet ≤ d) :
    Allowed (multiplicities hs he) ↔ HasEdgeFree G := by
  rw [hasEdgeFree_iff_odd_component_types]
  constructor
  · intro h c hc
    have ht := h (componentType hs he c) ((componentMultiplicity_eq hs he c).symm ▸ hc)
    exact hasEdgeFree_of_iso (ConnectedTypes.isoRepresentative c.connected_toSimpleGraph
      (component_support hs c) ((component_edges_le c).trans he)).symm
      ((ConnectedTypes.localWitness_out _).mpr ht)
  · intro h t ht
    have hn : 0 < multiplicities hs he t := by obtain ⟨k, e⟩ := ht; omega
    have hnonempty := Nat.card_pos_iff.mp hn
    obtain ⟨⟨c, hc⟩⟩ := hnonempty.1
    have hc' := h c ((componentMultiplicity_eq hs he c) ▸ (hc.symm ▸ ht))
    have hw := hasEdgeFree_of_iso (ConnectedTypes.isoRepresentative c.connected_toSimpleGraph
      (component_support hs c) ((component_edges_le c).trans he)) hc'
    exact hc ▸ (ConnectedTypes.localWitness_out _).mp hw

noncomputable def vertexWeight (m : ConnectedTypes d → ℕ) : ℕ :=
  ∑ t, m t * t.vertices

noncomputable def edgeWeight (m : ConnectedTypes d → ℕ) : ℕ :=
  ∑ t, m t * t.edges

abbrev CopyIndex (m : ConnectedTypes d → ℕ) := Σ t, Fin (m t)

noncomputable abbrev CopyVertices (m : ConnectedTypes d → ℕ) (j : CopyIndex m) :=
  Fin j.1.out.val.1.val

noncomputable abbrev assemble (m : ConnectedTypes d → ℕ) :
    SimpleGraph (Σ j, CopyVertices m j) :=
  familyGraph (fun j : CopyIndex m ↦ j.1.representative)

theorem assemble_support (m : ConnectedTypes d → ℕ) : (assemble m).support = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  obtain ⟨j, v⟩ := v
  have hv : v ∈ j.1.representative.support := by rw [j.1.out.property.2.1]; trivial
  obtain ⟨w, hw⟩ := hv
  exact ⟨⟨j, w⟩, rfl, hw⟩

theorem assemble_vertices (m : ConnectedTypes d → ℕ) :
    Nat.card (Σ j, CopyVertices m j) = vertexWeight m := by
  classical
  simp [vertexWeight, Nat.card_eq_fintype_card, Fintype.sum_sigma, CopyIndex, CopyVertices,
    ConnectedTypes.vertices_out, Finset.sum_const]

theorem assemble_edges (m : ConnectedTypes d → ℕ) :
    Nat.card (assemble m).edgeSet = edgeWeight m := by
  classical
  rw [← Nat.card_congr (familyEdgeEquiv (fun j : CopyIndex m ↦ j.1.representative))]
  rw [Nat.card_sigma]
  simp only [edgeWeight, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  change (∑ _ : Fin (m t), Nat.card t.representative.edgeSet) = m t * t.edges
  simp only [ConnectedTypes.edges_out, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

noncomputable def assembleMultiplicitiesIso (hs : G.support = Set.univ)
    (he : Nat.card G.edgeSet ≤ d) : G ≃g assemble (multiplicities hs he) := by
  classical
  let t := componentType hs he
  let fiber (k : ConnectedTypes d) : {c // t c = k} ≃ Fin (multiplicities hs he k) :=
    Finite.equivFinOfCardEq rfl
  let e := (Equiv.sigmaFiberEquiv t).symm.trans (Equiv.sigmaCongrRight fiber)
  refine (componentFamilyIso G).symm.trans (familyIso e fun c ↦ ?_)
  exact ConnectedTypes.isoRepresentative c.connected_toSimpleGraph (component_support hs c)
    ((component_edges_le c).trans he)

theorem multiplicities_assemble (m : ConnectedTypes d → ℕ) (he : edgeWeight m ≤ d) :
    multiplicities (assemble_support m) ((assemble_edges m).trans_le he) = m := by
  classical
  let e := familyComponentEquiv (K := fun j : CopyIndex m ↦ j.1.representative)
    (fun j ↦ j.1.out.property.1)
  have ht (c : (assemble m).ConnectedComponent) :
      componentType (assemble_support m) ((assemble_edges m).trans_le he) c = (e c).1 :=
    ConnectedTypes.ofGraph_eq_of_iso_representative _ _ _ (e c).1
      (familyComponentIso (K := fun j : CopyIndex m ↦ j.1.representative)
        (fun j ↦ j.1.out.property.1) c)
  funext t
  let f : {c : (assemble m).ConnectedComponent //
      componentType (assemble_support m) ((assemble_edges m).trans_le he) c = t} ≃
      {j : CopyIndex m // j.1 = t} :=
    Equiv.subtypeEquiv e (fun c ↦ by rw [ht])
  unfold multiplicities
  let g : {j : CopyIndex m // j.1 = t} ≃ Fin (m t) :=
    ⟨fun j ↦ j.property ▸ j.val.2, fun k ↦ ⟨⟨t, k⟩, rfl⟩,
      by rintro ⟨⟨u, k⟩, rfl⟩; rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr (f.trans g), Nat.card_fin]


end AndresRezan
