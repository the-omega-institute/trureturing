/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedTableScan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedTableScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read each face once on an outer cursor, verify its three incidence counts, and bound the complete pairing scan on an encoded payload. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedTriangleTest
import D5.S0.Computability.BinaryMachine.StackParse

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedTableScan
open Complexity StackProgram KleinOctantSATSharedAxisFaces
open KleinOctantSATPairedEdgeCount (payload)
open KleinOctantSATPairedRowMachine (bits values)
open KleinOctantSATPairedTriangleTest (state)
open KleinOctantSATPairedRowCheck (rowOK)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (Registers set)
set_option autoImplicit false

private def readAt (dst : Fin 14) := StackParse.readUnary (k:=13) 0 dst
private def readRow := seq (readAt 4) (seq (readAt 5) (readAt 6))
private def readEncoding := StackParse.readUnaryEncoding.sum (StackParse.readUnaryEncoding.sum StackParse.readUnaryEncoding)

private theorem read_run (r old : Face ℕ) (tail w : Word) (m n : ℕ) :
    ∃ t≤(bits old).length+2*(bits r).length+3, Exec readRow readRow.start
      (state (bits r++tail) w m n old) t (true,state tail w m n r) := by
  let c := SAT.writeNat (r 2)++tail
  let b := SAT.writeNat (r 1)++c
  let s := state (bits r++tail) w m n old
  let first := state b w m n (![r 0,old 1,old 2])
  let second := state c w m n (![r 0,r 1,old 2])
  have input : s 0=SAT.writeNat (r 0)++b := by
    change bits r++tail=_
    simp [bits,values,SAT.writeValues,b,c,List.append_assoc]
  have one := StackParse.exec_readUnary_encoded (k:=13) 0 4 (by decide) (r 0) b s input
  have two := StackParse.exec_readUnary_encoded (k:=13) 0 5 (by decide) (r 1) c first rfl
  have three := StackParse.exec_readUnary_encoded (k:=13) 0 6 (by decide) (r 2) tail second rfl
  have h₁ : set (set s 0 b) 4 (List.replicate (r 0) true)=first := by funext j; fin_cases j <;> rfl
  have h₂ : set (set first 0 c) 5 (List.replicate (r 1) true)=second := by funext j; fin_cases j <;> rfl
  have h₃ : set (set second 0 tail) 6 (List.replicate (r 2) true)=state tail w m n r := by funext j; fin_cases j <;> rfl
  rw [h₁] at one
  rw [h₂] at two
  rw [h₃] at three
  refine ⟨_,?_,exec_seq _ _ one (exec_seq _ _ two three)⟩
  change (unary (old 0)).length+2*r 0+4+((unary (old 1)).length+2*r 1+4+((unary (old 2)).length+2*r 2+4))≤_
  simp [bits,values,SAT.writeValues,KleinOctantSATAxisCycleWriter.unary]
  omega

private def body := seq readRow KleinOctantSATPairedTriangleTest.check
def scan := whileCounter (k:=13) 3 body
def encoding := Encoding.bool.sum (readEncoding.sum KleinOctantSATPairedTriangleTest.encoding)

private theorem body_run (rs : List (Face ℕ)) (r old : Face ℕ) (tail : Word) (n : ℕ) :
    let w := payload rs
    let m := rs.length
    ∃ t≤(bits old).length+2*(bits r).length+66*w.length+36*m+72, Exec body body.start
      (state (bits r++tail) w m n old) t (rowOK rs r,state tail w m n r) := by
  obtain ⟨t,ht,one⟩ := read_run r old tail (payload rs) rs.length n
  obtain ⟨s,hs,two⟩ := KleinOctantSATPairedTriangleTest.triangle_run rs tail n r
  exact ⟨t+s,by omega,exec_seq _ _ one two⟩

theorem scan_run (rs todo : List (Face ℕ)) (old : Face ℕ) :
    let w := payload rs
    let m := rs.length
    ∃ t out, t≤(bits old).length+3*(payload todo).length+todo.length*(66*w.length+36*m+73)+2 ∧
      Exec scan scan.start (state (payload todo) w m todo.length old) t (todo.all (rowOK rs),out) := by
  induction todo generalizing old with
  | nil =>
    refine ⟨2,_,by simp [payload],exec_whileCounter_done 3 body _ rfl⟩
  | cons r todo ih =>
    let w := payload rs
    let tail := payload todo
    let before := state (bits r++tail) w rs.length (todo.length+1) old
    have counter : before 3=true::unary todo.length := List.replicate_succ ..
    have updated : set before 3 (unary todo.length)=state (bits r++tail) w rs.length todo.length old := by
      funext j; fin_cases j <;> rfl
    obtain ⟨s,hs,one⟩ := body_run rs r old tail todo.length
    rw [←updated] at one
    cases h : rowOK rs r <;> rw [h] at one
    · refine ⟨s+1,state tail w rs.length todo.length r,?_,?_⟩
      · simp only [payload,List.flatMap_cons,List.length_cons,List.length_append,Nat.succ_mul] at *
        omega
      · simp only [List.all_cons,h,Bool.false_and,List.length_cons,payload,List.flatMap_cons]
        exact exec_whileCounter_failure 3 body counter one
    · obtain ⟨t,out,ht,rest⟩ := ih r
      refine ⟨s+t+1,out,?_,?_⟩
      · simp only [payload,List.flatMap_cons,List.length_cons,List.length_append,Nat.succ_mul] at *
        omega
      · simp only [List.all_cons,h,Bool.true_and,List.length_cons,payload,List.flatMap_cons]
        exact exec_whileCounter_next 3 body counter one rest

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedTableScan
