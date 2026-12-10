/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathGraphTransducer
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathGraphTransducer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalize a binary input to the selected edge table and compute its entire numbered path-graph file in single-tape polynomial time. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathFileWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathGraphTransducer
open Complexity StackProgram
open KleinOctantSATAxisTableWords (Table file emit)
open KleinOctantSATAxisColorReduction (selectGraph)
open KleinOctantSATFormulaGraphWords (serialize edgeBits)
open KleinOctantSATPathNumberedRows (graph sourceAt graphFile graph_file)
open KleinOctantSATPathFileWriter (writer encoding)
set_option autoImplicit false

def endpoints (G : Table 2) := List.ofFn (fun i : Fin G.rows => ((G.atIndex i 0).val,(G.atIndex i 1).val))

theorem serialized (G : Table 2) : serialize G.vertices (endpoints G)=file G := by
  simp only [serialize,endpoints,List.length_ofFn,file,emit,List.append_cancel_left_eq,
    List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simp [emit,edgeBits,List.ofFn_succ]

theorem expanded (G : Table 2) : KleinOctantSATPathFileWriter.file G.vertices (endpoints G)=file (graph G) := by
  have src (i : ℕ) : (endpoints G)[i]?.getD (0,0)=sourceAt G i := by
    by_cases h : i<G.rows <;> simp [endpoints,sourceAt,h]
  rw [←graph_file]
  simp only [KleinOctantSATPathFileWriter.file,KleinOctantSATPathPayloadWriter.rows,
    show (endpoints G).length=G.rows from List.length_ofFn,src,graphFile]
  congr 1
  unfold KleinOctantSATPathFileHeader.vertices KleinOctantSATPathBanLayout.palette KleinOctantSATPathGraphFiles.pathCount
  omega

theorem valid_run (G : Table 2) : ∃ s≤532*((file G).length+1)^2, ∃ r,
    Exec writer writer.start (KleinOctantSATBipyramidFileWriter.initial (file G)) s (true,r) ∧
      r 0=file (graph G) := by
  have h := KleinOctantSATPathFileWriter.file_run G.vertices (endpoints G)
  have size := KleinOctantSATPathFileWriter.input_bound G.vertices (endpoints G)
  rw [serialized,expanded] at h
  rw [serialized] at size
  exact ⟨_,size,_,h,rfl⟩

def expand (w : Word) := file (graph (selectGraph w))

theorem transducer_run (w : Word) : ∃ t r, t≤2540*(w.length+1)^2+984000 ∧
    StackMachine.runInput (compile (KleinOctantSATBipyramidHardness.withSelected writer)
      (KleinOctantSATBipyramidHardness.selectedEncoding encoding)) t w=some (true,r) ∧ r 0=expand w := by
  obtain ⟨t,s,r,ht,hs,h,out⟩ := KleinOctantSATBipyramidHardness.selected_run writer encoding w (valid_run (selectGraph w))
  refine ⟨t+s,r,?_,h,out⟩
  rcases hs with hs|hs <;> nlinarith only [ht,hs,Nat.zero_le w.length,Nat.zero_le (w.length^2)]

theorem polyTime : PolyTime expand := by
  apply StackCompile.polyTime_of_stack _ (fun L => 2540*(L+1)^2+984000)
    ((PolynomialBound.power 2540 2).add (PolynomialBound.constant 984000))
  exact transducer_run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathGraphTransducer
