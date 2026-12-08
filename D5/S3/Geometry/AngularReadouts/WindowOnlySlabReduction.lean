/- GID: D5/S3/Geometry/AngularReadouts/WindowOnlySlabReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/WindowOnlySlabReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Joining a six-clique gives a direct three-color reduction to the ordinary unpinned rectangular decision and to positivity of the all-ones rational slot polynomial. -/
import D5.S3.Geometry.AngularReadouts.WindowOnlySlabColoring
import D5.S3.Geometry.AngularReadouts.FixedSlotThreeColor
import D5.S3.Geometry.AngularReadouts.CentralTailPolynomial

namespace D5.S3.Geometry.AngularReadouts.WindowOnlySlabReduction
open BlueprintRayAddress IntervalTape IntervalGraphCompiler SparseSlotOrientations SparsePinnedRay
open FixedSlotThreeColor UnitSlabRecords WindowOnlySlabColoring AxisFramePolynomial
set_option autoImplicit false

def joinedEdges {v : ℕ} (es : List (Edge v)) : List (Edge (v+6)) :=
  (augment (List.finRange v) es).map (Prod.map finSumFinEquiv finSumFinEquiv)

private theorem palette {v : ℕ} (es : List (Edge v)) :
    Colorable 9 (joinedEdges es) ↔ ∃ c : Coloring v, Proper c es := by
  rw [←show Colorable 3 es ↔ ∃ c : Coloring v, Proper c es from Iff.rfl,
    ←joined (List.finRange v) es (fun e _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)]
  constructor
  · rintro ⟨j,proper⟩
    exact ⟨j ∘ finSumFinEquiv,fun e he => proper _ (List.mem_map.mpr ⟨e,he,rfl⟩)⟩
  · rintro ⟨j,proper⟩
    refine ⟨j ∘ finSumFinEquiv.symm,?_⟩
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    simpa using proper a ha

def frames {v : ℕ} (es : List (Edge v)) := length (joinedEdges es)+3

theorem decision {v : ℕ} (es : List (Edge v)) :
    BoxWitnessSearch.rectangular (∅ : Pins (frames es)) (windows (joinedEdges es)) 0 (box (frames es))=true ↔
      ∃ c : Coloring v, Proper c es :=
  (nine (joinedEdges es)).trans (palette es)

theorem resources {v : ℕ} (es : List (Edge v)) :
    frames es=48*v+7*es.length+144 ∧ (windows (joinedEdges es)).length=26*v+4*es.length+75 := by
  have count : (joinedEdges es).length=es.length+6*v+15 := by simp [joinedEdges,augmented_size]
  simp [frames,length,windows,window_count,tail,count]; omega

theorem all_ones {v : ℕ} (es : List (Edge v)) :
    0<MvPolynomial.aeval (fun _ => (1:ℚ)) (polynomial (∅ : Pins (frames es)) (windows (joinedEdges es)) 0 (box (frames es))) ↔
      ∃ c : Coloring v, Proper c es := by
  rw [←decision es,BoxWitnessSearch.accepts,polynomial,map_sum]
  simp_rw [CentralTailPolynomial.unit_score]
  classical
  rw [←Finset.sum_filter (p:=fun p => verify (∅ : Pins (frames es)) (windows (joinedEdges es)) 0 p=true)]
  simp [Finset.card_pos,Finset.Nonempty]

end D5.S3.Geometry.AngularReadouts.WindowOnlySlabReduction
