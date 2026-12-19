/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PackedBoundary
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/Family8All.allRows8_check
   digest: Packed boundary for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PackedMeshBridge

namespace CompatibleTriangulations

open Set FiniteMeshChecks

namespace PackedSignSearch

def supportsEdge {n : Nat} (s : Positive (Fin n)) (a b : Fin n) : Bool :=
  decide (a ≠ b) &&
    (decide (∀ c, c ≠ a → c ≠ b → s a b c = true) ||
     decide (∀ c, c ≠ a → c ≠ b → s a b c = false))

def boundaryLabels {n : Nat} (s : Positive (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun a => ∃ b, supportsEdge s a b = true)

theorem supportsEdge_iff {n : Nat} {s : Positive (Fin n)} {p : Fin n → CTPoint}
    (hp : ctGeneral p) (hm : Matches p s) (a b : Fin n) :
    supportsEdge s a b = true ↔ edgeSupports p a b := by
  simp only [supportsEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, edgeSupports]
  constructor
  · rintro ⟨hab, h | h⟩
    · exact ⟨hab, Or.inl (fun c hca hcb => (hm a b c hab hcb.symm hca).mp (h c hca hcb))⟩
    · exact ⟨hab, Or.inr (fun c hca hcb => turned_negative hp hm hab hcb.symm hca (h c hca hcb))⟩
  · rintro ⟨hab, h | h⟩
    · exact ⟨hab, Or.inl (fun c hca hcb => (hm a b c hab hcb.symm hca).mpr (h c hca hcb))⟩
    · refine ⟨hab, Or.inr (fun c hca hcb => ?_)⟩
      cases he : s a b c
      · rfl
      · exact ((h c hca hcb).not_gt ((hm a b c hab hcb.symm hca).mp he)).elim

theorem boundaryLabels_eq {n : Nat} [Nontrivial (Fin n)]
    {s : Positive (Fin n)} {p : Fin n → CTPoint} (hp : ctGeneral p) (hm : Matches p s) :
    (↑(boundaryLabels s) : Set (Fin n)) = ctBoundary p := by
  ext a
  simp only [boundaryLabels, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [boundary_iff_supporting_edge p hp a]
  exact exists_congr fun b => supportsEdge_iff hp hm a b

theorem boundaryLabels_card {n : Nat} [Nontrivial (Fin n)]
    {s : Positive (Fin n)} {p : Fin n → CTPoint} (hp : ctGeneral p) (hm : Matches p s) :
    (boundaryLabels s).card = (ctBoundary p).ncard := by
  rw [← boundaryLabels_eq hp hm, Set.ncard_coe_finset]

end PackedSignSearch

end CompatibleTriangulations
