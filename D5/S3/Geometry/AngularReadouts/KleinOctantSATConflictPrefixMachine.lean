/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATConflictPrefixMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATConflictPrefixMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Join all variable and occurrence rows as one machine starting at the original formula, with the exact ordered conflict payload and polynomial instruction bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATVariablePrefixMachine
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictCosts

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATConflictPrefixMachine
open Complexity StackProgram
open SAT (CNF encode)
open KleinOctantSATDirectoryRowFrame (bank slot framed)
open KleinOctantSATDirectoryRowSweep (width)
open KleinOctantSATFirstTrueConflictSuffix (cut variableRows)
open KleinOctantSATFirstTrueEdgeEnumeration (edgeList)
open KleinOctantSATVariablePrefixMachine (cursor)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (set)
set_option autoImplicit false

private def finish := seq (StackWords.clear (k:=12) 4)
  (seq (StackWords.copy 10 0 2) (StackFrame.lift slot KleinOctantSATClauseConflictSweep.writer))
def writer := seq KleinOctantSATVariablePrefixMachine.writer finish
def encoding := KleinOctantSATVariablePrefixMachine.encoding.sum (Encoding.bool.sum
  (StackWords.copyMapEncoding.sum KleinOctantSATClauseConflictSweep.encoding))

theorem run (f : CNF) : let w := encode f; let L := w.length
    ∃ t≤228*(L+1)^3, Exec writer writer.start (bank w [] [] [] 0 0 0 0 0) t
      (true,bank [] (((edgeList f).flatMap edgeBits).reverse) [] w (width f) 0 0 (cut f) 0) := by
  let w := encode f
  let L := w.length
  let k := cut f
  let o := ((variableRows f).flatMap edgeBits).reverse
  let r := bank [] o [] w k (cursor f) 0 k 0
  obtain ⟨a,ha,first⟩ := KleinOctantSATVariablePrefixMachine.run f
  have clear := StackWords.exec_clear (k:=12) 4 r
  let s := bank [] o [] w k 0 0 k 0
  have clr : set r 4 []=s := by funext i; fin_cases i <;> rfl
  rw [clr,show (r 4).length=cursor f from List.length_replicate] at clear
  have copy := StackWords.exec_copy (k:=12) 10 0 2 (by decide) (by decide) (by decide) s rfl
  have cp : set s 0 (s 10)=bank w o [] w k 0 0 k 0 := by funext i; fin_cases i <;> rfl
  rw [cp,show (s 0).length=0 by rfl,Nat.zero_add] at copy
  have last := framed (KleinOctantSATClauseConflictSweep.run f k [] o) [] w k 0
  simp only [List.append_nil] at last
  have cost := KleinOctantSATClauseConflictCosts.source_bound f
  have hk : (KleinOctantSATFirstTrueVertexNumbers.nameList f).length≤L := (List.length_filter_le ..).trans_eq List.length_range
  have cnt := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at cnt
  change f.length+f.flatten.length≤L at cnt
  have hc : cursor f≤3*L := by unfold cursor width cut; split <;> omega
  rw [KleinOctantSATFirstTrueConflictSuffix.layout,List.flatMap_append,List.reverse_append]
  refine ⟨_,?_,exec_seq _ _ first (exec_seq _ _ clear (exec_seq _ _ copy last))⟩
  change a≤182*(L+1)^3 at ha
  change KleinOctantSATClauseConflictSweep.ticks k f≤30*(L+1)^3 at cost
  change a+(cursor f+2+(5*L+6+_))≤228*(L+1)^3
  nlinarith only [ha,cost,hc,Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATConflictPrefixMachine
