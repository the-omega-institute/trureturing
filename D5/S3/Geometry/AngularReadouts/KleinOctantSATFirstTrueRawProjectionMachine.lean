/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueRawProjectionMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueRawProjectionMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On the canonical source encoding, compute the rational projection directory on one fixed binary tape machine. Combine the name and count passes with the writer and bound the execution in the original source bit length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRawStatistics
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedDirectory

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRawProjectionMachine
open Complexity StackProgram
open SAT (CNF encode)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
open KleinOctantSATFirstTrueCNFCounter (edgeSum)
open KleinOctantSATFirstTrueProjectionBlocks (blocks)
open KleinOctantSATFirstTrueProjectionLength (bits)
open KleinOctantSATFirstTrueProjectionDirectory (directory)
open KleinOctantSATFirstTrueStatisticWriter (statistics ticks)
open KleinOctantSATFirstTrueRawStatistics (bank)
set_option autoImplicit false

private def slot : Fin 9 → Fin 16 := ![0,1,2,3,4,5,6,7,9]
private def writer := StackFrame.lift slot KleinOctantSATFirstTrueStatisticWriter.program
def program := seq KleinOctantSATFirstTrueRawStatistics.program writer

private theorem blocks_eq (f : CNF) : let ns := nameList f; let m := f.flatten.length
    bits (blocks ns m (ns.length+f.length) (3*ns.length+m+edgeSum f))=directory f := by
  let ns := nameList f
  let m := f.flatten.length
  let b := edgeSum f
  have h := KleinOctantSATFirstTrueProjectionBlocks.directory_eq f
  change bits (blocks ns m (ns.length+f.length) (ns.length+b+(2*ns.length+m)))=_ at h
  change bits (blocks ns m (ns.length+f.length) (3*ns.length+m+b))=directory f
  rwa [show 3*ns.length+m+b=ns.length+b+(2*ns.length+m) by omega]

/-- The first term accounts for scanning the source; the second is linear in the emitted directory. -/
theorem render (f : CNF) : let w := encode f; let D := (directory f).length
    ∃ u r, u ≤ 150*(w.length+1)^2+16*D+26 ∧ Exec program program.start (bank w [] 0 0 0 0) u (true,r) ∧
      r 0=directory f := by
  let ns := nameList f
  let m := f.flatten.length
  let c := f.length
  let b := edgeSum f
  let w := statistics f
  let mid := bank w [] ns.length b m c
  obtain ⟨t,ht,h⟩ := KleinOctantSATFirstTrueRawStatistics.source_run f
  obtain ⟨out,k,post⟩ := KleinOctantSATFirstTrueStatisticWriter.render ns m c b
  have view : StackFrame.pull slot mid=KleinOctantSATFirstTrueStatisticWriter.initial w := by
    funext i; fin_cases i <;> rfl
  obtain ⟨r,run,proj,_⟩ := StackFrame.exec_lift slot (by decide) _ k mid view
  have hw := KleinOctantSATFirstTrueStatisticWriter.bounds ns m c b
  have eq := blocks_eq f
  change bits (blocks ns m (ns.length+c) (3*ns.length+m+b))=directory f at eq
  dsimp only at hw
  rw [eq] at hw post
  have sz : m+c+b≤(KleinOctantSATFirstTrueStatisticWriter.input ns m c b).length := by
    simp only [KleinOctantSATFirstTrueStatisticWriter.input,bits,SAT.writeValues,List.length_append,
      List.length_nil,SATBounds.writeNat_length]
    omega
  change t≤150*((encode f).length+1)^2+5*(m+c+b)+18 at ht
  exact ⟨_,r,by omega,exec_seq _ _ h run,(congrFun proj 0).trans post⟩

private noncomputable def encoding {L : Type} [Fintype L] (start : L) : Encoding L :=
  let e := (Fintype.equivFin L).trans (finCongr (show Fintype.card L=Fintype.card L-1+1 by
    have := Fintype.card_pos_iff.mpr (⟨start⟩ : Nonempty L)
    omega))
  ⟨_,e,e.symm,e.symm_apply_apply⟩
private noncomputable def countEncoding :=
  let bit := Encoding.bool
  let unit := Encoding.unit
  let readN := StackParse.readUnaryEncoding
  let add := StackTableauArithmetic.addEncoding
  let prep := StackTableauArithmetic.prependNatEncoding
  let lit := encoding (KleinOctantSATFirstTrueLiteralProbe.probe false).start
  let probeBranch := StackControl.chooseEncoding lit (Encoding.fin 2)
  let query := StackWords.copyMapEncoding.sum (unit.sum (unit.sum (probeBranch.sum probeBranch)))
  let update := (unit.sum (bit.sum (unit.sum unit))).sum
    ((unit.sum ((prep.sum bit).sum (unit.sum unit))).sum
      ((Encoding.fin 3).sum (add.sum (bit.sum (bit.sum (bit.sum bit))))))
  let signed := (bit.sum readN).sum (query.sum update)
  let literal := unit.sum (unit.sum (signed.sum signed))
  let clause := readN.sum ((bit.sum literal).sum bit)
  (readN.sum StackWords.copyMapEncoding).sum (bit.sum (clause.sum (Encoding.fin 3)))

private noncomputable def programEncoding :=
  (KleinOctantSATFirstTrueNameDirectoryMachine.programEncoding.sum
    (countEncoding.sum
      (StackTableauArithmetic.prependNatEncoding.sum
        (StackTableauArithmetic.prependNatEncoding.sum StackTableauArithmetic.prependNatEncoding)))).sum
    KleinOctantSATFirstTrueStatisticWriter.programEncoding
noncomputable def machine := compile program programEncoding

/-- A fixed single-tape transducer produces the complete directory from the original encoded formula. -/
theorem directory_tape (f : CNF) : let w := encode f; let L := w.length
    ∃ t tape, t≤52000000000*(L+1)^4 ∧ Complexity.runInput (StackCompile.compile machine) t w=some (true,tape) ∧
      tape.output=directory f := by
  let w := encode f
  let L := w.length
  let D := (directory f).length
  obtain ⟨u,r,hu,h,out⟩ := render f
  have start : (StackMachine.initial machine w).registers=bank w [] 0 0 0 0 := by
    funext i; fin_cases i <;> rfl
  have comp := compile_exec programEncoding h
  have stack : StackMachine.runInput machine u w=some (true,r) := by
    change StackMachine.run machine u ⟨machine.start,(StackMachine.initial machine w).registers⟩=_
    rw [start]
    exact comp
  obtain ⟨t,tape,ht,run,output⟩ := StackCompile.simulate machine u _ _ stack
  have bd := KleinOctantSATFirstTrueIndexedDirectory.directory_length f
  change D≤1760*(L+1)^2 at bd
  change u≤150*(L+1)^2+16*D+26 at hu
  have us : u≤28400*(L+1)^2 := by nlinarith only [hu,bd,Nat.zero_le L,Nat.zero_le (L^2)]
  refine ⟨t,tape,ht.trans ?_,run,output.trans out⟩
  change 2*L+2*15+9+u*(4*((15+1)*(L+u+1)+1)+13) ≤ 52000000000*(L+1)^4
  calc
    _ ≤ 2*L+2*15+9+(28400*(L+1)^2)*(4*(16*(L+28400*(L+1)^2+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRawProjectionMachine
