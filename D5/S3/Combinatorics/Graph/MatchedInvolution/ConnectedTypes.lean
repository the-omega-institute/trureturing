/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/ConnectedTypes
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: none
   digest: Ordinary connected nonisolated graph types with bounded edge count admit canonical quotient representatives and invariant edge and vertex weights. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.MatchedInvolutions
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators

namespace AndresRezan
open SimpleGraph
open scoped BigOperators


/-- Connected nonisolated graphs with at most `d` edges, before quotienting. -/
def ConnectedGraphs (d : ℕ) :=
  {x : Σ k : Fin (d + 2), SimpleGraph (Fin k.val) //
    x.2.Connected ∧ x.2.support = Set.univ ∧ Nat.card x.2.edgeSet ≤ d}

def connectedIsoSetoid (d : ℕ) : Setoid (ConnectedGraphs d) where
  r a b := Nonempty (a.val.2 ≃g b.val.2)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨i⟩ ↦ ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ ↦ ⟨i.trans j⟩⟩

abbrev ConnectedTypes (d : ℕ) := Quotient (connectedIsoSetoid d)

instance (d : ℕ) : Finite (ConnectedGraphs d) := by
  classical
  delta ConnectedGraphs
  infer_instance

noncomputable instance (d : ℕ) : Fintype (ConnectedTypes d) := Fintype.ofFinite _

namespace ConnectedTypes

def vertices {d : ℕ} : ConnectedTypes d → ℕ :=
  Quotient.lift (fun a ↦ a.val.1.val) (by
    rintro a b ⟨i⟩
    simpa using Fintype.card_congr i.toEquiv)

noncomputable def edges {d : ℕ} : ConnectedTypes d → ℕ :=
  Quotient.lift (fun a ↦ Nat.card a.val.2.edgeSet)
    (fun _ _ ⟨i⟩ ↦ Nat.card_congr i.mapEdgeSet)

def localWitness {d : ℕ} : ConnectedTypes d → Prop :=
  Quotient.lift (fun a ↦ HasEdgeFree a.val.2)
    (fun _ _ ⟨i⟩ ↦ propext ⟨hasEdgeFree_of_iso i, hasEdgeFree_of_iso i.symm⟩)

private noncomputable def labelGraph {V : Type} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (hc : G.Connected) (hs : G.support = Set.univ) (hd : Nat.card G.edgeSet ≤ d) :
    ConnectedGraphs d := by
  classical
  have hk := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at hk
  let e := Fintype.equivFin V
  let i := Iso.map e G
  refine ⟨⟨⟨Fintype.card V, by omega⟩, G.map e.toEmbedding⟩, ?_, ?_, ?_⟩
  · exact hc.map i.toHom i.toEquiv.surjective
  · rw [support_map, hs, Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  · exact (Nat.card_congr i.mapEdgeSet).symm.trans_le hd

noncomputable def ofGraph {V : Type} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (hc : G.Connected) (hs : G.support = Set.univ) (hd : Nat.card G.edgeSet ≤ d) :
    ConnectedTypes d :=
  Quotient.mk (connectedIsoSetoid d) (labelGraph G hc hs hd)

noncomputable abbrev representative {d : ℕ} (t : ConnectedTypes d) := t.out.val.2

theorem vertices_out {d : ℕ} (t : ConnectedTypes d) :
    t.out.val.1.val = t.vertices := congrArg vertices (Quotient.out_eq t)

theorem edges_out {d : ℕ} (t : ConnectedTypes d) :
    Nat.card t.representative.edgeSet = t.edges := congrArg edges (Quotient.out_eq t)

theorem localWitness_out {d : ℕ} (t : ConnectedTypes d) :
    HasEdgeFree t.representative ↔ t.localWitness := by
  exact Iff.of_eq (congrArg localWitness (Quotient.out_eq t))

theorem edges_pos {d : ℕ} (t : ConnectedTypes d) : 0 < t.edges := by
  rw [← edges_out]
  obtain ⟨v⟩ := t.out.property.1.nonempty
  have hv : v ∈ t.representative.support := by rw [t.out.property.2.1]; trivial
  obtain ⟨w, hw⟩ := hv
  let : Nonempty t.representative.edgeSet := ⟨⟨s(v, w), hw⟩⟩
  exact Nat.card_pos

theorem edges_le {d : ℕ} (t : ConnectedTypes d) : t.edges ≤ d :=
  (edges_out t) ▸ t.out.property.2.2

theorem ofGraph_eq_iff {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (cg : G.Connected) (sg : G.support = Set.univ) (eg : Nat.card G.edgeSet ≤ d)
    (ch : H.Connected) (sh : H.support = Set.univ) (eh : Nat.card H.edgeSet ≤ d) :
    ofGraph G cg sg eg = ofGraph H ch sh eh ↔ Nonempty (G ≃g H) := by
  let ig := Iso.map (Fintype.equivFin V) G
  let ih := Iso.map (Fintype.equivFin W) H
  unfold ofGraph
  exact ⟨fun h ↦ (Quotient.exact (s := connectedIsoSetoid d) h).map
    (fun i ↦ ig.trans (i.trans ih.symm)),
    fun ⟨i⟩ ↦ Quotient.sound (s := connectedIsoSetoid d) ⟨ig.symm.trans (i.trans ih)⟩⟩

noncomputable def isoRepresentative {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hc : G.Connected) (hs : G.support = Set.univ) (he : Nat.card G.edgeSet ≤ d) :
    G ≃g (ofGraph G hc hs he).representative :=
  (Iso.map (Fintype.equivFin V) G).trans
    (Classical.choice (Quotient.exact (s := connectedIsoSetoid d)
      (Quotient.out_eq (ofGraph G hc hs he)))).symm

theorem ofGraph_eq_of_iso_representative {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hc : G.Connected) (hs : G.support = Set.univ) (he : Nat.card G.edgeSet ≤ d)
    (t : ConnectedTypes d) (i : G ≃g t.representative) :
    ofGraph G hc hs he = t := by
  exact (Quotient.sound (s := connectedIsoSetoid d)
    ⟨(Iso.map (Fintype.equivFin V) G).symm.trans i⟩).trans (Quotient.out_eq t)


end ConnectedTypes
end AndresRezan
