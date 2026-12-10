/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedPayloadMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedPayloadMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Append the entire marker suffix to the original conflict payload in a single raw-input program. Recover the number of names from the doubled offset and retain the full graph vertex count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATConflictPrefixMachine
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerLayout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedPayloadMachine
open Complexity StackProgram
open SAT (CNF encode)
open KleinOctantSATDirectoryRowFrame (bank extend slot framed)
open KleinOctantSATFirstTrueConflictSuffix (cut)
open KleinOctantSATDirectoryRowSweep (width)
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
open KleinOctantSATFirstTrueEdgeEnumeration (edgeList)
open KleinOctantSATFirstTrueNumberedGraph (originalCount vertexCount rows)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (set)
set_option autoImplicit false

private def halve := whileCounter 11 (seq (pop (k:=12) 11) (push 6 true))
private abbrev stage (w out src : Word) (p d h : ℕ) := extend (state w out 0 p 0 h 0 0) [] src d 0

private theorem half_run (w out src : Word) (p d h : ℕ) : Exec halve halve.start (stage w out src p (2*d) h)
    (5*d+2) (true,stage w out src p 0 (h+d)) := by
  induction d generalizing h with
  | zero => simp; exact exec_whileCounter_done 11 _ _ rfl
  | succ d ih =>
    let r (n h : ℕ) := stage w out src p n h
    have dec (n h : ℕ) : set (r (n+1) h) 11 (unary n)=r n h := by funext i; fin_cases i <;> rfl
    have inc : set (r (2*d) h) 6 (true::unary h)=r (2*d) (h+1) := by funext i; fin_cases i <;> rfl
    have pop' := exec_pop (k:=12) 11 (r (2*d+1) h)
    rw [show ((r (2*d+1) h) 11).tail=unary (2*d) by rfl,dec] at pop'
    have put := exec_push (k:=12) 6 true (r (2*d) h)
    rw [show (r (2*d) h) 6=unary h from rfl,inc] at put
    have action := exec_seq _ _ pop' put
    rw [←dec (2*d+1) h] at action
    have all := exec_whileCounter_next 11 _ (show r (2*d+2) h 11=true::unary (2*d+1) from rfl)
      action (ih (h+1))
    rw [show 2*(d+1)=2*d+2 by omega,show 5*(d+1)+2=2+2+(5*d+2)+1 by omega,show h+(d+1)=h+1+d by omega]
    exact all

private def setup := seq (StackWords.transfer (k:=12) 3 4) (seq halve (StackWords.copy 10 0 2))
private def appendMarkers := seq setup (StackFrame.lift slot KleinOctantSATFirstTrueMarkerSweep.writer)
def writer := seq KleinOctantSATConflictPrefixMachine.writer appendMarkers
def encoding := KleinOctantSATConflictPrefixMachine.encoding.sum
  (((Encoding.fin 3).sum ((Encoding.bool.sum (Encoding.bool.sum Encoding.bool)).sum StackWords.copyMapEncoding)).sum
    KleinOctantSATFirstTrueMarkerSweep.encoding)

theorem run (f : CNF) : let w := encode f; let L := w.length
    ∃ t≤405*(L+1)^3, Exec writer writer.start (bank w [] [] [] 0 0 0 0 0) t
      (true,bank [] (((rows f).flatMap edgeBits).reverse) [] w (width f) (vertexCount f) 0 0 0) := by
  let w := encode f
  let L := w.length
  let d := (nameList f).length
  let k := cut f
  let p := width f
  let o := ((edgeList f).flatMap edgeBits).reverse
  let r := bank [] o [] w p 0 0 k 0
  obtain ⟨a,ha,first⟩ := KleinOctantSATConflictPrefixMachine.run f
  have transfer := StackWords.exec_transfer (k:=12) 3 4 (by decide) r
  have mv : set (set r 3 []) 4 ((r 3).reverse++r 4)=stage [] o w p k 0 := by
    change set (set r 3 []) 4 ((List.replicate p true).reverse++[])=_
    rw [List.reverse_replicate,List.append_nil]
    funext i; fin_cases i <;> rfl
  rw [mv,show (r 3).length=p from List.length_replicate] at transfer
  have half := half_run [] o w p d 0
  rw [Nat.zero_add] at half
  let s := stage [] o w p 0 d
  have copy := StackWords.exec_copy (k:=12) 10 0 2 (by decide) (by decide) (by decide) s rfl
  have cp : set s 0 (s 10)=stage w o w p 0 d := by funext i; fin_cases i <;> rfl
  rw [cp,show (s 0).length=0 by rfl,Nat.zero_add] at copy
  have last := framed (KleinOctantSATFirstTrueMarkerSweep.run f d p 0 [] o) [] w 0 0
  have ord : KleinOctantSATFirstTrueMarkerSweep.payload d p f=KleinOctantSATFirstTrueNumberedGraph.markerRows f := KleinOctantSATFirstTrueMarkerLayout.ordered f
  rw [List.append_nil,ord] at last
  simp only [rows,List.flatMap_append,List.reverse_append]
  refine ⟨_,?_,exec_seq _ _ first (exec_seq _ _ (exec_seq _ _ transfer (exec_seq _ _ half copy)) last)⟩
  have cost := KleinOctantSATFirstTrueMarkerLayout.source_bound f
  have nd : d≤L := (List.length_filter_le ..).trans_eq List.length_range
  have count := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at count
  change f.length+f.flatten.length≤L at count
  have hp : p≤3*L := by change 2*d+f.flatten.length≤3*L; omega
  change a≤228*(L+1)^3 at ha
  change KleinOctantSATFirstTrueMarkerSweep.ticks d p f≤150*(L+1)^2 at cost
  change a+(2*p+2+(5*d+2+(5*L+6))+_)≤405*(L+1)^3
  nlinarith only [ha,cost,nd,hp,Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedPayloadMachine
