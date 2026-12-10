/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Write the name directory followed by the literal address directory on the same binary tape starting from the source CNF alone. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedLookup

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexWriter
open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantSATFirstTrueIndexedLookup (indexFile)
open KleinOctantSATFirstTrueAddressSweep (writer)
set_option autoImplicit false

private def nameSlot (j : Fin 10) : Fin 11 := ⟨j.val,by omega⟩
private def addressSlot : Fin 9 → Fin 11 := ![6,10,2,3,4,5,1,7,9]
private def flush := seq (StackWords.transfer (k:=10) 0 2)
  (seq (StackWords.transfer 10 0) (StackWords.transfer 2 0))
def program := seq (StackFrame.lift nameSlot KleinOctantSATFirstTrueNameDirectoryMachine.program)
  (seq (StackFrame.lift addressSlot writer) flush)
private def enc := KleinOctantSATFirstTrueNameDirectoryMachine.programEncoding.sum
  (KleinOctantSATFirstTrueAddressMachine.writerLabels.sum ((Encoding.fin 3).sum ((Encoding.fin 3).sum (Encoding.fin 3))))
noncomputable def machine := compile program enc

def initial (w : Word) : Registers 10 := fun i => if i=0 then w else []
private theorem flush_run (names addrs : Word) (s : Registers 10) (n : s 0=names)
    (a : s 10=addrs.reverse) (empty : s 2=[]) :
    ∃ out, Exec flush flush.start s (2*names.length+2+(2*addrs.length+2+(2*names.length+2)))
      (true,out) ∧ out 0=names++addrs := by
  let mid := set (set s 0 []) 2 names.reverse
  have one := StackWords.exec_transfer (k:=10) 0 2 (by decide) s
  rw [n,empty,List.append_nil] at one
  have inA : mid 10=addrs.reverse := a
  have e0 : mid 0=[] := rfl
  have two := StackWords.exec_transfer (k:=10) 10 0 (by decide) mid
  rw [inA,e0,List.length_reverse,List.reverse_reverse,List.append_nil] at two
  let rest := set (set mid 10 []) 0 addrs
  have e2 : rest 2=names.reverse := rfl
  have three := StackWords.exec_transfer (k:=10) 2 0 (by decide) rest
  rw [e2,List.length_reverse,List.reverse_reverse,show rest 0=addrs from rfl] at three
  exact ⟨_,exec_seq _ _ one (exec_seq _ _ two three),rfl⟩

theorem program_run (f : SAT.CNF) : let w := SAT.encode f; let L := w.length
    ∃ t out, t ≤ 110*(L+1)^2 ∧ Exec program program.start (initial w) t (true,out) ∧ out 0=indexFile f := by
  let w := SAT.encode f
  let L := w.length
  let ns := KleinOctantSATFirstTrueNameDirectoryMachine.directory f
  let ds := KleinOctantSATFirstTrueAddressSweep.directory f
  obtain ⟨t,ht,nameRun⟩ := KleinOctantSATFirstTrueNameDirectoryMachine.program_run f
  have start : StackFrame.pull nameSlot (initial w)=KleinOctantSATFirstTrueNameDirectory.bank w [] [] 0 0 0 0 := by
    funext j; fin_cases j <;> rfl
  obtain ⟨mid,run1,post,keep⟩ := StackFrame.exec_lift nameSlot (by decide +revert) _ nameRun (initial w) start
  have file : mid 0=ns := congrFun post 0
  have spare : mid 10=[] := keep 10 (by decide)
  have ready : StackFrame.pull addressSlot mid=KleinOctantSATFirstTrueAddressFields.state w [] 0 0 0 0 0 := by
    funext j; fin_cases j
    · exact congrFun post 6
    · exact spare
    · exact congrFun post 2
    · exact congrFun post 3
    · exact congrFun post 4
    · exact congrFun post 5
    · exact congrFun post 1
    · exact congrFun post 7
    · exact congrFun post 9
  obtain ⟨u,hu,addrRun⟩ := KleinOctantSATFirstTrueAddressSweep.writer_run f
  obtain ⟨s,run2,after,frame⟩ := StackFrame.exec_lift addressSlot (by decide +revert) _ addrRun mid ready
  obtain ⟨last,finish,result⟩ := flush_run ns ds s ((frame 0 (by decide)).trans file) (congrFun after 1) (congrFun after 2)
  refine ⟨_,last,?_,exec_seq _ _ run1 (exec_seq _ _ run2 finish),result⟩
  have hns := KleinOctantSATFirstTrueNameDirectoryMachine.directory_length f
  have hds := KleinOctantSATFirstTrueIndexedLookup.address_length f
  have count := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at count
  change ns.length ≤ L at hns
  change ds.length ≤ f.flatten.length*L at hds
  have le : f.flatten.length ≤ L := by dsimp [L,w]; omega
  have dsBound := hds.trans (Nat.mul_le_mul_right L le)
  change t ≤ 40*(L+1)^2 at ht
  change u ≤ 60*(L+1)^2 at hu
  change t+(u+(2*ns.length+2+(2*ds.length+2+(2*ns.length+2)))) ≤ 110*(L+1)^2
  nlinarith only [ht,hu,hns,dsBound,Nat.zero_le L,Nat.zero_le (L^2)]

theorem tape_run (f : SAT.CNF) : let w := SAT.encode f; let L := w.length
    ∃ t tape, t ≤ 550000*(L+1)^4 ∧ Complexity.runInput (StackCompile.compile machine) t w =
      some (true,tape) ∧ tape.output=indexFile f := by
  let L := (SAT.encode f).length
  obtain ⟨u,out,hu,ex,result⟩ := program_run f
  have run : StackMachine.runInput machine u (SAT.encode f)=some (true,out) := compile_exec _ ex
  obtain ⟨t,tape,ht,h,ho⟩ := StackCompile.simulate machine u _ _ run
  refine ⟨t,tape,ht.trans ?_,h,ho.trans result⟩
  change u ≤ 110*(L+1)^2 at hu
  change 2*L+2*10+9+u*(4*((10+1)*(L+u+1)+1)+13) ≤ 550000*(L+1)^4
  calc
    _ ≤ 2*L+2*10+9+110*(L+1)^2*(4*(11*(L+110*(L+1)^2+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexWriter
