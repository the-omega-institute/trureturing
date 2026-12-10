/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedFileScan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedFileScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read both file headers and check all edge incidences on a valid face file in quadratic stack time measured in the actual number of input bits. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedTableScan

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedFileScan
open Complexity StackProgram KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
open KleinOctantSATPairedEdgeCount (payload)
open KleinOctantSATPairedRowMachine (bits values)
open KleinOctantSATPairedTriangleTest (state)
open KleinOctantSATPairedRowCheck (rowOK)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (Registers set)
set_option autoImplicit false

private def toNat {v : ℕ} (r : Face (Fin v)) : Face ℕ := fun j => (r j).val
def rows (T : Table 3) := (List.ofFn T.atIndex).map toNat
private theorem bits_eq {v : ℕ} (r : Face (Fin v)) :
    bits (toNat r)=emit (fun i => SAT.writeNat i.val) r := by
  simp [bits,values,toNat,emit,List.ofFn_succ,SAT.writeValues]

theorem file_layout (T : Table 3) : file T=SAT.writeNat T.vertices++(SAT.writeNat T.rows++payload (rows T)) := by
  simp only [file,payload,rows,emit,List.flatMap_map,List.append_assoc,bits_eq]
  rfl

private theorem count_map {v : ℕ} (rs : List (Face (Fin v))) (x y : Fin v) :
    KleinOctantSATPairedRowCheck.count (rs.map toNat) x.val y.val=KleinOctantSATPairedRowCheck.count rs x y := by
  unfold KleinOctantSATPairedRowCheck.count
  rw [List.countP_map]
  rfl

theorem all_iff (T : Table 3) : (rows T).all (rowOK (rows T))=KleinOctantSATPairedRowCheck.check T := by
  unfold KleinOctantSATPairedRowCheck.check rows
  rw [List.all_map]
  congr 1
  funext r
  simp only [Function.comp_apply,rowOK,toNat,count_map]

private def readV := StackParse.readUnary (k:=13) 0 4
private def readM := StackParse.readUnary (k:=13) 0 2
private def copyW := StackWords.copy (k:=13) 0 1 7
private def copyM := StackWords.copy (k:=13) 2 3 7
private def setup := seq readV (seq readM (seq copyW copyM))
private def setupEncoding := StackParse.readUnaryEncoding.sum (StackParse.readUnaryEncoding.sum
  (StackWords.copyMapEncoding.sum StackWords.copyMapEncoding))

def init (w : Word) := state w [] 0 0 (fun _ => 0)
private def saved (v : ℕ) : Face ℕ := ![v,0,0]

private theorem setup_run (v m : ℕ) (w : Word) :
    Exec setup setup.start (init (SAT.writeNat v++(SAT.writeNat m++w))) (2*v+7*m+5*w.length+20)
      (true,state w w m m (saved v)) := by
  let a := init (SAT.writeNat v++(SAT.writeNat m++w))
  let b := state (SAT.writeNat m++w) [] 0 0 (saved v)
  let c := state w [] m 0 (saved v)
  let d := state w w m 0 (saved v)
  let e := state w w m m (saved v)
  have one := StackParse.exec_readUnary_encoded (k:=13) 0 4 (by decide) v (SAT.writeNat m++w) a rfl
  have two := StackParse.exec_readUnary_encoded (k:=13) 0 2 (by decide) m w b rfl
  have three := StackWords.exec_copy (k:=13) 0 1 7 (by decide) (by decide) (by decide) c rfl
  have four := StackWords.exec_copy (k:=13) 2 3 7 (by decide) (by decide) (by decide) d rfl
  have ab : set (set a 0 (SAT.writeNat m++w)) 4 (List.replicate v true)=b := by funext j; fin_cases j <;> rfl
  have bc : set (set b 0 w) 2 (List.replicate m true)=c := by funext j; fin_cases j <;> rfl
  have cd : set c 1 (c 0)=d := by funext j; fin_cases j <;> rfl
  have de : set d 3 (d 2)=e := by funext j; fin_cases j <;> rfl
  rw [ab] at one
  rw [bc] at two
  rw [cd] at three
  rw [de] at four
  have run := exec_seq _ _ one (exec_seq _ _ two (exec_seq _ _ three four))
  change Exec setup setup.start a (0+2*v+4+(0+2*m+4+(0+5*w.length+6+(0+5*(unary m).length+6)))) (true,e) at run
  rw [show (unary m).length=m from List.length_replicate] at run
  convert run using 1; omega

def program := seq setup KleinOctantSATPairedTableScan.scan
def encoding := setupEncoding.sum KleinOctantSATPairedTableScan.encoding

theorem valid_run (T : Table 3) : ∃ t out, t≤130*((file T).length+1)^2 ∧
    Exec program program.start (init (file T)) t (KleinOctantSATPairedRowCheck.check T,out) := by
  let rs := rows T
  let w := payload rs
  have len : rs.length=T.rows := by simp [rs,rows]
  have input := setup_run T.vertices T.rows w
  rw [←file_layout T] at input
  obtain ⟨t,out,ht,run⟩ := KleinOctantSATPairedTableScan.scan_run rs rs (saved T.vertices)
  rw [len] at run ht
  rw [all_iff T] at run
  refine ⟨_,out,?_,exec_seq _ _ input run⟩
  have initial : (bits (saved T.vertices)).length=T.vertices+3 := by simp [bits,values,saved,SAT.writeValues]
  rw [initial] at ht
  have length : (file T).length=T.vertices+T.rows+w.length+2 := by
    simp only [file_layout,List.length_append,SATBounds.writeNat_length]
    change _=T.vertices+T.rows+(payload (rows T)).length+2
    omega
  change t≤T.vertices+3+3*w.length+T.rows*(66*w.length+36*T.rows+73)+2 at ht
  rw [length]
  nlinarith [Nat.zero_le (T.vertices*w.length),Nat.zero_le (T.vertices*T.rows),Nat.zero_le (w.length*T.rows)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedFileScan
