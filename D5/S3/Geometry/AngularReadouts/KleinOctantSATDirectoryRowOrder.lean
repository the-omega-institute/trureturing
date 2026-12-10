/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATDirectoryRowOrder
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATDirectoryRowOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Show that streaming consecutive false and true rows for each directory entry reproduces the canonical variable prefix, even when raw names have gaps. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowSweep

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowOrder
open Complexity.SAT (CNF)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
open KleinOctantSATFirstTrueConflictSuffix (cut variableRows)
open KleinOctantSATFirstTrueVariableRows (row variablePrefix)
open KleinOctantSATDirectoryRowSweep (pair rows)
set_option autoImplicit false

private def indexed (f : CNF) (x : ℕ) (vs : List ℕ) :=
  (List.range (2*vs.length)).flatMap fun i => row f (x+i) (vs[i/2]?.getD 0) (decide (i%2=1))

private theorem consecutive (f : CNF) (vs : List ℕ) (x : ℕ) : indexed f x vs=rows f x vs := by
  induction vs generalizing x with
  | nil => simp [indexed,rows]
  | cons v vs ih =>
    rw [rows,←ih (x+2)]
    simp only [indexed,List.length_cons,show 2*(vs.length+1)=2+2*vs.length by omega,List.range_add,List.flatMap_append,
      show List.range 2=[0,1] by decide,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_map,pair,List.append_assoc]
    simp only [Nat.zero_div,Nat.zero_mod,Nat.add_zero,List.getElem?_cons_zero,Option.getD_some,
      Nat.reduceDiv,Nat.reduceEqDiff,decide_false,decide_true]
    congr 1
    congr 1
    apply List.flatMap_congr
    intro i _
    simp only [show (2+i)/2=i/2+1 by omega,List.getElem?_cons_succ,
      show (2+i)%2=i%2 by omega,Nat.add_assoc]

theorem canonical (f : CNF) : rows f 0 (nameList f)=variableRows f := by
  rw [←KleinOctantSATFirstTrueVariableRows.prefix_eq,←consecutive]
  have nums : (List.finRange (cut f)).map Fin.val=List.range (cut f) := by simp
  unfold indexed variablePrefix
  rw [←nums,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  have h : i.val/2<(nameList f).length := by have := i.isLt; unfold cut at *; omega
  simp [List.getElem?_eq_getElem h]
  rfl

end D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowOrder
