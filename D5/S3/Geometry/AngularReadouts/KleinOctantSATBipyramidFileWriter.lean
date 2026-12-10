/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidFileWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidFileWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read a graph file and generate the entire paired bipyramid face file including both headers in quadratically many finite-stack instructions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidEdgeSweep

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidFileWriter
open Complexity StackProgram
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATAxisGraphWriter (inputRows)
open KleinOctantSATAxisTableWords (Table file file_bounds)
open KleinOctantSATBipyramidFiles (table file_length)
open StackMachine (Registers set)
set_option autoImplicit false

def initial (w : Word) := state w [] 0 0 0 0 0 0

private def header := seq (StackParse.readUnary (k:=8) 0 5) (StackParse.readUnary 0 6)
def writer := seq header (seq KleinOctantSATBipyramidEdgeSweep.sweep KleinOctantSATGraphFileFinish.finish)
def encoding := (StackParse.readUnaryEncoding.sum StackParse.readUnaryEncoding).sum
  (KleinOctantSATBipyramidEdgeSweep.encoding.sum KleinOctantSATGraphFileFinish.finishEncoding)

private theorem read_header (v n : ℕ) (payload : Word) :
    Exec header header.start (initial (SAT.writeNat v++(SAT.writeNat n++payload))) (2*v+2*n+8)
      (true,state payload [] 0 0 v n 0 0) := by
  let a := initial (SAT.writeNat v++(SAT.writeNat n++payload))
  let b := state (SAT.writeNat n++payload) [] 0 0 v 0 0 0
  have one := StackParse.exec_readUnary_encoded (k:=8) 0 5 (by decide) v (SAT.writeNat n++payload) a rfl
  have two := StackParse.exec_readUnary_encoded (k:=8) 0 6 (by decide) n payload b rfl
  have ab : set (set a 0 (SAT.writeNat n++payload)) 5 (List.replicate v true)=b := by funext j; fin_cases j <;> rfl
  have bc : set (set b 0 payload) 6 (List.replicate n true)=state payload [] 0 0 v n 0 0 := by
    funext j; fin_cases j <;> rfl
  rw [ab,show (a 5).length=0 from rfl,Nat.zero_add] at one
  rw [bc,show (b 6).length=0 from rfl,Nat.zero_add] at two
  have run := exec_seq _ _ one two
  rw [show 2*v+4+(2*n+4)=2*v+2*n+8 by omega] at run
  exact run

theorem writer_bound (G : Table 2) :
    let v := G.vertices; let n := G.rows; let buf := KleinOctantSATBipyramidBlockWriter.segment G.atIndex v
    ∃ t≤2*v+2*n+8+(n*(46*v+140*(v+6*n)+452)+2+(2*buf.length+5*(12*n)+5*(v+6*n)+14)),
      ∃ r, Exec writer writer.start (initial (file G)) t (true,r) ∧ r 0=file (table G) := by
  let v := G.vertices
  let n := G.rows
  let payload := inputRows G.atIndex
  let buf := KleinOctantSATBipyramidBlockWriter.segment G.atIndex v
  have ha := read_header v n payload
  have input : file G=SAT.writeNat v++(SAT.writeNat n++payload) := by simp [file,payload,v,n,List.append_assoc]
  rw [←input] at ha
  obtain ⟨s,hs,loop⟩ := KleinOctantSATBipyramidEdgeSweep.sweep_run G.atIndex [] [] v 0
  simp only [List.append_nil,Nat.zero_add] at loop
  have finish := KleinOctantSATGraphFileFinish.finish_run buf (v+6*n) (12*n)
  have all := exec_seq _ _ ha (exec_seq _ _ loop finish)
  have written : file (table G)=SAT.writeNat (v+6*n)++SAT.writeNat (12*n)++buf := by
    simpa only [v,n,buf,Nat.mul_comm 6 G.rows,Nat.mul_comm 12 G.rows] using KleinOctantSATBipyramidBlockWriter.file_layout G
  refine ⟨_,?_,_,all,written.symm⟩
  change s≤n*(46*v+140*(v+6*n)+452)+2 at hs
  change 2*v+2*n+8+(s+_)≤2*v+2*n+8+(n*(46*v+140*(v+6*n)+452)+2+(2*buf.length+5*(12*n)+5*(v+6*n)+14))
  omega

theorem valid_run (G : Table 2) :
    ∃ t≤1800*((file G).length+1)^2, ∃ r, Exec writer writer.start (initial (file G)) t (true,r)
      ∧ r 0=file (table G) := by
  let v := G.vertices
  let n := G.rows
  let L := (file G).length
  let buf := KleinOctantSATBipyramidBlockWriter.segment G.atIndex v
  obtain ⟨t,ht,r,ex,out⟩ := writer_bound G
  refine ⟨t,ht.trans ?_,r,ex,out⟩
  have small := (file_bounds G).1
  change v+n+2≤L at small
  have rowCost := Nat.mul_le_mul (show n≤L by omega) (show 46*v+140*(v+6*n)+452≤886*L+452 by omega)
  have wordCost := Nat.mul_le_mul (show 36*n≤36*L by omega) (show v+6*n≤6*L by omega)
  have size := file_length G
  rw [KleinOctantSATBipyramidBlockWriter.file_layout] at size
  simp only [List.length_append] at size
  change _≤v+18*n+2+36*n*(v+6*n) at size
  change 2*v+2*n+8+(n*(46*v+140*(v+6*n)+452)+2+(2*buf.length+5*(12*n)+5*(v+6*n)+14))≤1800*(L+1)^2
  nlinarith only [small,rowCost,wordCost,size,Nat.zero_le v,Nat.zero_le n,
    Nat.zero_le (SAT.writeNat (v+6*n)).length,Nat.zero_le (SAT.writeNat (12*n)).length]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidFileWriter
