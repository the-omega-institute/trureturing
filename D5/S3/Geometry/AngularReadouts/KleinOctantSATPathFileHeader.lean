/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathFileHeader
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathFileHeader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read the source graph header, write the two expanded graph counts, and initialize all counters for the edge sweeps. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathPayloadWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathFileHeader
open Complexity StackProgram
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATLiteralGraphFields (Piece word time program program_run nums labelsEncoding add_word)
open KleinOctantSATAxisCycleWriter (bank unary)
open KleinOctantSATPathBanLayout (palette)
open KleinOctantSATPathPayloadWriter (copy_run)
open StackMachine (Registers set)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def vertices (v m : ℕ) := palette v m+3
def count (v m : ℕ) := 5*(m+2*v)+3
def header (v m : ℕ) := SAT.writeNat (vertices v m)++SAT.writeNat (count v m)
private def field (a b : ℕ) : List Piece :=
  [.ticks 3]++List.replicate a (.extra 0)++List.replicate b (.extra 1)++[.number 1]
private def fields := field 6 1++field 10 4
private def read := seq (StackParse.readUnary (k:=8) 0 3) (StackParse.readUnary 0 4)
private def setup := seq (StackWords.copy (k:=8) 3 7 2) (seq (StackWords.copy 4 8 2)
  (seq (StackWords.copy 4 6 2) (seq (StackControl.moveWord 3 4 2) (StackTableauArithmetic.addLength 7 4 2))))
def writer := seq read (seq (program fields) setup)
def encoding := (StackParse.readUnaryEncoding.sum StackParse.readUnaryEncoding).sum
  ((labelsEncoding fields).sum (StackWords.copyMapEncoding.sum (StackWords.copyMapEncoding.sum
    (StackWords.copyMapEncoding.sum (StackControl.moveEncoding.sum StackTableauArithmetic.addEncoding)))))

private theorem read_run (w : Word) (v m : ℕ) :
    Exec read read.start (state (SAT.writeNat v++SAT.writeNat m++w) [] 0 0 0 0 0 0) (2*v+4+(2*m+4))
      (true,state w [] v m 0 0 0 0) := by
  let t := SAT.writeNat m++w
  let r := state (SAT.writeNat v++t) [] 0 0 0 0 0 0
  let s := state t [] v 0 0 0 0 0
  have a := StackParse.exec_readUnary_encoded (k:=8) 0 3 (by decide) v t r rfl
  have b := StackParse.exec_readUnary_encoded (k:=8) 0 4 (by decide) m w s rfl
  have rs : set (set r 0 t) 3 (List.replicate v true)=s := by funext q; fin_cases q <;> rfl
  have end' : set (set s 0 w) 4 (List.replicate m true)=state w [] v m 0 0 0 0 := by funext q; fin_cases q <;> rfl
  rw [rs,show (r 3).length=0 by rfl,Nat.zero_add] at a
  rw [end',show (s 4).length=0 by rfl,Nat.zero_add] at b
  rw [List.append_assoc]
  exact exec_seq _ _ a b

private theorem emit_run (w : Word) (v m : ℕ) :
    Exec (program fields) (program fields).start (state w [] v m 0 0 0 0) (80*v+35*m+111)
      (true,state w (header v m).reverse v m 0 0 0 0) := by
  let r := state w [] v m 0 0 0 0
  have h := program_run fields (nums v m 0) 0 [] r
  have frame (o : Word) : bank (nums v m 0) 0 o r=state w o v m 0 0 0 0 := by
    funext q; fin_cases q <;> rfl
  have join (a k : ℕ) (t : Word) : unary a++(SAT.writeNat k++t)=SAT.writeNat (a+k)++t := by
    rw [←List.append_assoc,add_word]
  have bytes : fields.flatMap (word (nums v m 0))=header v m := by
    simp [fields,field,List.replicate_succ,word,nums,header,add_word,join]
    congr 2 <;> simp only [vertices,count,palette] <;> omega
  have cost : (fields.map (time (nums v m 0))).sum+1=80*v+35*m+111 := by
    simp only [fields,field,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate_nat,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,time,nums,Matrix.cons_val_zero,Matrix.cons_val_one]
    omega
  rw [bytes,cost,List.append_nil,frame,frame] at h
  exact h

private theorem setup_run (w out : Word) (v m : ℕ) :
    Exec setup setup.start (state w out v m 0 0 0 0) (14*v+11*m+28)
      (true,state w out 0 (2*v) 0 m v m) := by
  let r := state w out v m 0 0 0 0
  let s := state w out v m 0 0 v 0
  let t := state w out v m 0 0 v m
  let u := state w out v m 0 m v m
  let y := state w out 0 v 0 m v m
  have a := copy_run 3 7 (a:=v) (b:=0) (r:=r) (s:=s) (by decide) (by decide) (by decide)
    rfl rfl rfl (by funext q; fin_cases q <;> rfl)
  have b := copy_run 4 8 (a:=m) (b:=0) (r:=s) (s:=t) (by decide) (by decide) (by decide)
    rfl rfl rfl (by funext q; fin_cases q <;> rfl)
  have c := copy_run 4 6 (a:=m) (b:=0) (r:=t) (s:=u) (by decide) (by decide) (by decide)
    rfl rfl rfl (by funext q; fin_cases q <;> rfl)
  have d := StackControl.exec_moveWord (k:=8) 3 4 2 (by decide) (by decide) (by decide) u rfl
  have e := StackTableauArithmetic.exec_addLength (k:=8) 7 4 2 (by decide) (by decide) (by decide) y rfl
  have uy : set (set u 3 []) 4 (u 3)=y := by funext q; fin_cases q <;> rfl
  have end' : set y 4 (List.replicate v true++y 4)=state w out 0 (2*v) 0 m v m := by
    rw [show 2*v=v+v by omega]
    funext q; fin_cases q <;> first | rfl | exact (List.replicate_add ..).symm
  rw [uy,show (u 3).length=v from List.length_replicate,show (u 4).length=m from List.length_replicate] at d
  rw [show (y 7).length=v from List.length_replicate,end'] at e
  rw [show 14*v+11*m+28=0+5*v+6+(0+5*m+6+(0+5*m+6+(m+4*v+6+(5*v+4)))) by omega]
  exact exec_seq _ _ a (exec_seq _ _ b (exec_seq _ _ c (exec_seq _ _ d e)))

theorem header_run (v m : ℕ) (w : Word) :
    Exec writer writer.start (state (SAT.writeNat v++SAT.writeNat m++w) [] 0 0 0 0 0 0) (96*v+48*m+147)
      (true,state w (header v m).reverse 0 (2*v) 0 m v m) := by
  rw [show 96*v+48*m+147=2*v+4+(2*m+4)+(80*v+35*m+111+(14*v+11*m+28)) by omega]
  exact exec_seq _ _ (read_run ..) (exec_seq _ _ (emit_run ..) (setup_run ..))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathFileHeader
