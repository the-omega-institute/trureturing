/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathFileWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathFileWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compile the graph-to-graph expansion from its serialized input to the complete forward output file. Give exact bit and instruction counts even for repeated rows and arbitrary unary endpoints. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathFileHeader

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathFileWriter
open Complexity StackProgram
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATFormulaGraphWords (edgeBits serialize)
open KleinOctantSATPathFileHeader (vertices count header)
open KleinOctantSATPathBanLayout (palette)
open KleinOctantSATPathPayloadWriter (rows)
open KleinOctantSATPathBanSweep (Batch batchRows edges offsets stride)
open StackMachine (set)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def file (v : ℕ) (es : List (ℕ × ℕ)) := serialize (vertices v es.length) (rows v es)
def elapsed (v : ℕ) (es : List (ℕ × ℕ)) := 96*v+48*es.length+147+
  KleinOctantSATPathPayloadWriter.ticks v es+(2*(file v es).length+2)
def writer := seq (seq KleinOctantSATPathFileHeader.writer KleinOctantSATPathPayloadWriter.writer) (StackWords.transfer (k:=8) 1 0)
def encoding := (KleinOctantSATPathFileHeader.encoding.sum KleinOctantSATPathPayloadWriter.encoding).sum (Encoding.fin 3)
abbrev machine := compile writer encoding

theorem file_layout (v : ℕ) (es : List (ℕ × ℕ)) :
    file v es=header v es.length++(rows v es).flatMap edgeBits := by
  simp [file,serialize,header,rows,KleinOctantSATPathNumberedRows.rows,count,
    KleinOctantSATPathGraphFiles.pathCount,Nat.mul_comm v 2,List.append_assoc]

theorem file_run (v : ℕ) (es : List (ℕ × ℕ)) : let m := es.length; let p := palette v m
    Exec writer writer.start (state (serialize v es) [] 0 0 0 0 0 0) (elapsed v es)
      (true,state (file v es) [] p p (v+v) 0 v m) := by
  let m := es.length
  let p := palette v m
  let r := state [] (file v es).reverse p p (v+v) 0 v m
  have a := KleinOctantSATPathFileHeader.header_run v m (es.flatMap edgeBits)
  have b := KleinOctantSATPathPayloadWriter.payload_run v es [] (header v m).reverse
  dsimp only [m] at b
  simp only [List.append_nil,←List.reverse_append,←file_layout] at b
  have c := StackWords.exec_transfer (k:=8) 1 0 (by decide) r
  have end' : set (set r 1 []) 0 ((r 1).reverse++r 0)=state (file v es) [] p p (v+v) 0 v m := by
    change set (set r 1 []) 0 ((file v es).reverse.reverse++[])=_
    rw [List.reverse_reverse,List.append_nil]
    funext j; fin_cases j <;> rfl
  rw [end',show (r 1).length=(file v es).length from List.length_reverse] at c
  exact exec_seq _ _ (exec_seq _ _ a b) c

theorem compiled_run (v : ℕ) (es : List (ℕ × ℕ)) : let m := es.length; let p := palette v m
    StackMachine.runInput machine (elapsed v es) (serialize v es)=
      some (true,state (file v es) [] p p (v+v) 0 v m) := by
  have h := compile_exec encoding (file_run v es)
  have init (w : Word) : state w [] 0 0 0 0 0 0=(fun j => if j=0 then w else []) := by
    funext j; fin_cases j <;> rfl
  rw [init] at h
  exact h

def endpointSum (es : List (ℕ × ℕ)) := (es.map (fun e => e.1+e.2)).sum

theorem input_length (v : ℕ) (es : List (ℕ × ℕ)) :
    (serialize v es).length=v+3*es.length+endpointSum es+2 := by
  have payload : (es.flatMap edgeBits).length=endpointSum es+2*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp [endpointSum] at ih ⊢
      simp [edgeBits] at *
      omega
  simp [serialize,payload]
  omega

private theorem batch_length (b : Batch) (x p n : ℕ) :
    ((batchRows b x p n).flatMap edgeBits).length=match b with
      | .source => n*(2*x+2*p+4)+2*n^2
      | .sync => n*(4*x+4*p+11)+8*n^2 := by
  cases b <;> induction n generalizing x with
  | zero => simp [batchRows]
  | succ n ih =>
    rw [batchRows,List.flatMap_append,List.length_append,ih]
    simp [edges,offsets,stride,edgeBits]
    ring

theorem output_length (v : ℕ) (es : List (ℕ × ℕ)) : let m := es.length
    (file v es).length=endpointSum es+76*v^2+10*m^2+57*v*m+27*m+69*v+20 := by
  have cyc (p : ℕ) : ((KleinOctantSATPathStreamWriter.cycle p).flatMap edgeBits).length=6*p+12 := by
    simp [KleinOctantSATPathStreamWriter.cycle,edgeBits]; omega
  simp only [file_layout,header,rows,KleinOctantSATPathPassLayout.ordered,KleinOctantSATPathBanLayout.ordered,
    List.flatMap_append,List.length_append,KleinOctantSATPathPassLayout.path_length,batch_length,cyc,
    SATBounds.writeNat_length,vertices,count,palette,endpointSum]
  ring

theorem exact_time (v : ℕ) (es : List (ℕ × ℕ)) : let m := es.length
    elapsed v es=10*endpointSum es+532*v^2+70*m^2+405*v*m+241*m+540*v+280 := by
  simp only [elapsed,KleinOctantSATPathPayloadWriter.exact_time,output_length,endpointSum]
  ring

theorem input_bound (v : ℕ) (es : List (ℕ × ℕ)) :
    elapsed v es ≤ 532*((serialize v es).length+1)^2 := by
  rw [exact_time,input_length]
  generalize endpointSum es=s
  generalize es.length=m
  nlinarith only [Nat.zero_le v,Nat.zero_le m,Nat.zero_le s,Nat.zero_le (m^2),Nat.zero_le (s^2),
    Nat.zero_le (m*v),Nat.zero_le (s*m),Nat.zero_le (s*v)]

theorem output_time (v : ℕ) (es : List (ℕ × ℕ)) : let D := (file v es).length
    6*D+160≤elapsed v es ∧ elapsed v es≤10*D+80 := by
  dsimp only
  rw [exact_time,output_length]
  constructor <;> nlinarith only [Nat.zero_le v,Nat.zero_le es.length,Nat.zero_le (endpointSum es),
    Nat.zero_le (v^2),Nat.zero_le (es.length^2),Nat.zero_le (v*es.length)]

theorem formula_file (f : SAT.CNF) : file (KleinOctantSATFirstTrueNumberedGraph.vertexCount f)
    (KleinOctantSATFirstTrueNumberedGraph.rows f)=KleinOctantSATFirstTrueMeshEmitter.intermediate f := by
  unfold file vertices palette KleinOctantSATFirstTrueMeshEmitter.intermediate KleinOctantSATFirstTrueMeshEmitter.sites
  congr 1
  simp only [KleinOctantSATPathGraphFiles.pathCount]
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathFileWriter
