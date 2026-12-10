/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedSourceFileMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedSourceFileMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the entire ordered signed source table from a valid syntax word, including its vertex and edge count headers and forward-ordered binary payload, in cubic stack time. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedHeaderScan
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedSourceFileMachine
open Complexity StackProgram
open SAT (CNF encode writeNat)
open KleinOctantSATFirstTrueNumberedGraph (vertexCount rows)
open KleinOctantSATFirstTrueSourceReduction (sourceFile)
open KleinOctantSATDirectoryRowFrame (bank)
open KleinOctantSATDirectoryRowSweep (width)
open KleinOctantSATFormulaGraphWords (edgeBits serialize)
open StackMachine (set)
set_option autoImplicit false

private def header := seq (StackTableauArithmetic.prependNat (k:=12) 5 0 2) (StackTableauArithmetic.prependNat 4 0 2)
def writer := seq KleinOctantSATSignedPayloadMachine.writer (seq KleinOctantSATSignedHeaderScan.scan header)
def encoding := KleinOctantSATSignedPayloadMachine.encoding.sum (KleinOctantSATSignedHeaderScan.encoding.sum
  (StackTableauArithmetic.prependNatEncoding.sum StackTableauArithmetic.prependNatEncoding))

theorem run (f : CNF) : let w := encode f; let L := w.length
    ∃ t≤800*(L+1)^3, Exec writer writer.start (bank w [] [] [] 0 0 0 0 0) t
      (true,bank (sourceFile f) [] [] w (width f) (vertexCount f) (rows f).length 0 0) := by
  let w := encode f
  let L := w.length
  let es := rows f
  let v := vertexCount f
  let n := es.length
  let bits := es.flatMap edgeBits
  let x := width f
  let r := bank bits [] [] w x v n 0 0
  obtain ⟨a,ha,body⟩ := KleinOctantSATSignedPayloadMachine.run f
  have scan := KleinOctantSATSignedHeaderScan.run es w x v
  have cnt := StackTableauArithmetic.exec_prependNat (k:=12) 5 0 2 (by decide) (by decide) (by decide) r rfl
  let s := bank (writeNat n++bits) [] [] w x v n 0 0
  have cn : set r 0 (writeNat n++r 0)=s := by funext i; fin_cases i <;> rfl
  rw [show (r 5).length=n from List.length_replicate,cn] at cnt
  have vert := StackTableauArithmetic.exec_prependNat (k:=12) 4 0 2 (by decide) (by decide) (by decide) s rfl
  have done' : set s 0 (writeNat v++s 0)=bank (sourceFile f) [] [] w x v n 0 0 := by
    simp only [sourceFile,serialize,List.append_assoc]
    funext i; fin_cases i <;> rfl
  rw [show (s 4).length=v from List.length_replicate,done'] at vert
  refine ⟨_,?_,exec_seq _ _ body (exec_seq _ _ scan (exec_seq _ _ cnt vert))⟩
  let T := KleinOctantSATFirstTrueSignedTable.table f
  obtain ⟨hv,hn⟩ := KleinOctantSATFirstTrueSignedTable.bounds (f:=f)
  have card : n=T.rows := by change (rows f).length=_; rw [KleinOctantSATFirstTrueNumberedGraph.row_list,List.length_ofFn]
  have vcard : v=T.vertices := KleinOctantSATFirstTrueNumberedGraph.vertex_count f
  change T.vertices≤4*L at hv
  change T.rows≤9*L^2+3*L at hn
  rw [←card] at hn
  rw [←vcard] at hv
  have hfile := (KleinOctantSATAxisTableWords.file_bounds T).2
  change (KleinOctantSATAxisTableWords.file T).length≤T.vertices+T.rows+2+T.rows*(2*T.vertices) at hfile
  rw [←KleinOctantSATFirstTrueSourceReduction.source_eq f,←vcard,←card] at hfile
  simp only [sourceFile,serialize,List.length_append,SATBounds.writeNat_length] at hfile
  change v+1+(n+1)+bits.length≤v+n+2+n*(2*v) at hfile
  have prod := Nat.mul_le_mul hn (Nat.mul_le_mul_left 2 hv)
  change a≤405*(L+1)^3 at ha
  change a+(2*bits.length+n+2+(5*n+6+(5*v+6)))≤800*(L+1)^3
  nlinarith only [ha,hfile,prod,hn,hv,Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedSourceFileMachine
