/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATDirectoryRowInput
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATDirectoryRowInput
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the sorted name directory and the occurrence offset from the raw source alone. Preserve a source copy for all subsequent variable-row scans. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowFrame

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowInput
open Complexity StackProgram
open SAT (CNF encode)
open KleinOctantSATDirectoryRowFrame (bank)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
open KleinOctantSATFirstTrueNameDirectory (fields)
open KleinOctantSATFirstTrueNameDirectoryMachine (directory)
open KleinOctantSATFirstTrueConflictSuffix (cut)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (set)
set_option autoImplicit false

private def slot (i : Fin 10) : Fin 13 :=
  if i.val=6 then 10 else if i.val=8 then 12 else ⟨i.val,by omega⟩
private theorem index (i : Fin 10) : (slot i).val = if i.val=6 then 10 else if i.val=8 then 12 else i.val := by
  unfold slot; split_ifs <;> rfl
private def collect := StackFrame.lift slot KleinOctantSATFirstTrueNameDirectoryMachine.program
private def unpack := seq (StackControl.moveWord (k:=12) 0 9 2)
  (seq (StackParse.readUnary 9 11) (StackTableauArithmetic.addLength 12 11 2))
def writer := seq collect unpack
def encoding := KleinOctantSATFirstTrueNameDirectoryMachine.programEncoding.sum
  (StackControl.moveEncoding.sum (StackParse.readUnaryEncoding.sum StackTableauArithmetic.addEncoding))

private theorem collect_run (f : CNF) :
    let w := encode f
    ∃ t≤40*(w.length+1)^2, Exec collect collect.start (bank w [] [] [] 0 0 0 0 0) t
      (true,bank (directory f) [] [] w 0 0 0 0 (nameList f).length) := by
  let r := bank (encode f) [] [] [] 0 0 0 0 0
  have inj : Function.Injective slot := by
    intro a b e
    have h := congrArg (Fin.val (n:=13)) e
    apply Fin.ext
    simp only [index] at h
    split_ifs at h <;> omega
  obtain ⟨t,ht,ex⟩ := KleinOctantSATFirstTrueNameDirectoryMachine.program_run f
  have view : StackFrame.pull slot r=KleinOctantSATFirstTrueNameDirectory.bank (encode f) [] [] 0 0 0 0 := by
    funext i; fin_cases i <;> rfl
  obtain ⟨last,run,post,keep⟩ := StackFrame.exec_lift slot inj _ ex r view
  have external (i : Fin 13) (hi : i.val=6 ∨ i.val=8 ∨ i.val=11) (j : Fin 10) : i≠slot j := by
    intro e
    have h := congrArg (Fin.val (n:=13)) e
    simp only [index] at h
    split_ifs at h <;> omega
  have eq : last=bank (directory f) [] [] (encode f) 0 0 0 0 (nameList f).length := by
    funext i; fin_cases i
    · exact congrFun post 0
    · exact congrFun post 1
    · exact congrFun post 2
    · exact congrFun post 3
    · exact congrFun post 4
    · exact congrFun post 5
    · exact keep 6 (external 6 (by decide))
    · exact congrFun post 7
    · exact keep 8 (external 8 (by decide))
    · exact congrFun post 9
    · exact congrFun post 6
    · exact keep 11 (external 11 (by decide))
    · exact congrFun post 8
  exact ⟨t,ht,eq ▸ run⟩

theorem run (f : CNF) :
    let w := encode f; let vs := nameList f
    ∃ t≤60*(w.length+1)^2, Exec writer writer.start (bank w [] [] [] 0 0 0 0 0) t
      (true,bank [] [] (fields vs) w 0 0 0 (cut f) vs.length) := by
  let w := encode f
  let xs := nameList f
  let d := xs.length
  let file := directory f
  let r := bank file [] [] w 0 0 0 0 d
  obtain ⟨t,ht,ex⟩ := collect_run f
  have mv := StackControl.exec_moveWord (k:=12) 0 9 2 (by decide) (by decide) (by decide) r rfl
  have move : set (set r 0 []) 9 (r 0)=bank [] [] file w 0 0 0 0 d := by funext i; fin_cases i <;> rfl
  rw [move,show (r 9).length=0 by rfl,Nat.zero_add] at mv
  let s := bank [] [] file w 0 0 0 0 d
  have read := StackParse.exec_readUnary_encoded (k:=12) 9 11 (by decide) d (fields xs) s
    (KleinOctantSATFirstTrueNameDirectoryMachine.layout f)
  have put : set (set s 9 (fields xs)) 11 (List.replicate d true)=bank [] [] (fields xs) w 0 0 0 d d := by
    funext i; fin_cases i <;> rfl
  rw [put,show (s 11).length=0 by rfl,Nat.zero_add] at read
  let u := bank [] [] (fields xs) w 0 0 0 d d
  have add := StackTableauArithmetic.exec_addLength (k:=12) 12 11 2 (by decide) (by decide) (by decide) u rfl
  rw [show (u 12).length=d from List.length_replicate] at add
  have final' : set u 11 (List.replicate d true++u 11)=bank [] [] (fields xs) w 0 0 0 (cut f) d := by
    have rep : List.replicate d true++u 11=unary (cut f) := by
      change List.replicate d true++List.replicate d true=List.replicate (2*d) true
      rw [←List.replicate_add,two_mul]
    rw [rep]; funext i; fin_cases i <;> rfl
  rw [final'] at add
  refine ⟨_,?_,exec_seq _ _ ex (exec_seq _ _ mv (exec_seq _ _ read add))⟩
  have sz := KleinOctantSATFirstTrueNameDirectoryMachine.directory_length f
  have nd : d≤w.length := (List.length_filter_le ..).trans_eq List.length_range
  change t+(4*file.length+6+(2*d+4+(5*d+4)))≤60*(w.length+1)^2
  change file.length≤w.length at sz
  change t≤40*(w.length+1)^2 at ht
  nlinarith only [ht,sz,nd,Nat.zero_le w.length,Nat.zero_le (w.length^2)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowInput
