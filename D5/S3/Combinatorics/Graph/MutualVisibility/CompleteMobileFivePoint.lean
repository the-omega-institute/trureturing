/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint
   mirror-E: none(waiver:kernel-checked-computation)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.result; instance=D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/LabeledCertificate.completeA
   digest: Complete and ordinary mobility have maximum four on five-point segment disjointness graphs. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.Classification
import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.CertificateImport
import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.OrdinaryUpperBound

/-! The five-point case of completely mobile mutual visibility on segment
disjointness graphs. The vertices are actual closed segments. -/

set_option autoImplicit false

namespace CompleteMobileFivePoint

open VisibilityGeometry (PointIndex RPoint)
open VisibilityGeometry.FiveOrderTypes (Representative GeneralPosition repEdges
  classifyGeometricSegmentGraph)
open VisibilitySourceBridge (certificateGraph GeometricSegment geometricSegmentGraph)
open CompleteMobileTransport (FullyCoveringTrace HasFullyCoveringTrace occupiedBy)

private theorem repEdges_cases (r : Representative) :
    repEdges r = FivePointVisibility.edgesA ∨ repEdges r = FivePointVisibility.edgesB ∨
      repEdges r = edgesC := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

open CompleteMobileTransport CompleteMobileCertificate in
private theorem representative_trace (r : Representative) :
    HasFullyCoveringTrace (Fin 4) (certificateGraph (repEdges r)) := by
  fin_cases r
  · exact ⟨_, _, ofCertificate completeA⟩
  · exact ⟨_, _, ofCertificate completeB⟩
  · exact ⟨_, _, ofCertificate completeC⟩

noncomputable local instance (p : PointIndex → RPoint) : DecidableEq (GeometricSegment p) :=
  Classical.decEq _

/-- On the disjointness graph of five planar points in general position, four
labels admit a trace in which each label visits every segment. Every completely
mobile trace has at most four labels, and ordinary mobility also has maximum four. -/
theorem result (p : PointIndex → RPoint) (hp : Function.Injective p)
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ Collinear ℝ ({p i, p j, p k} : Set RPoint)) :
    HasFullyCoveringTrace (Fin 4) (geometricSegmentGraph p) ∧
      (∀ k : Nat, HasFullyCoveringTrace (Fin k) (geometricSegmentGraph p) → k ≤ 4) ∧
      (∃ S : Finset (GeometricSegment p), VisibilityIsoTransfer.Mobile (geometricSegmentGraph p) S ∧
        S.card = 4) ∧
      ∀ S : Finset (GeometricSegment p), VisibilityIsoTransfer.Mobile (geometricSegmentGraph p) S →
        S.card ≤ 4 := by
  obtain ⟨r, _, e, _⟩ := classifyGeometricSegmentGraph p (show GeneralPosition p from ⟨hp, hcol⟩)
  obtain ⟨launch, trace, htrace⟩ := representative_trace r
  have h4 := CompleteMobileTransport.fullyCoveringTrace_map e.symm htrace
  have ordinaryBound {S : Finset (GeometricSegment p)}
      (hS : VisibilityIsoTransfer.Mobile (geometricSegmentGraph p) S) : S.card ≤ 4 :=
    CompleteMobileUpper.card_le_four_of_iso (repEdges_cases r) e hS
  have cardOccupied {k : Nat} {s : Fin k → GeometricSegment p}
      {ts : List (Fin k → GeometricSegment p)}
      (h : FullyCoveringTrace (geometricSegmentGraph p) s ts) : (occupiedBy s).card = k := by
    have hs : s ∈ ts := by
      obtain ⟨tail, rfl⟩ := h.eq_cons
      exact List.mem_cons_self ..
    rw [occupiedBy, Finset.card_image_of_injective _ (h.distinct s hs),
      Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨_, _, h4⟩, ?_, ⟨_, h4.toOrdinaryMobile 0, cardOccupied h4⟩, fun _ => ordinaryBound⟩
  intro k hk
  by_cases hz : k = 0
  · simp [hz]
  obtain ⟨_, _, h⟩ := hk
  rw [← cardOccupied h]
  exact ordinaryBound (h.toOrdinaryMobile ⟨0, Nat.pos_of_ne_zero hz⟩)

end CompleteMobileFivePoint
