/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueAddressMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueAddressMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compile the address-directory writer and explicitly reverse the accumulated output onto the output tape. The complete legal-input transformation has quadratic stack time and quartic single-tape time. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueAddressSweep

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueAddressMachine
open Complexity StackProgram KleinOctantSATFirstTrueAddressFields KleinOctantSATFirstTrueAddressSweep
open KleinOctantSATAxisCycleWriter (fieldEncoding)
set_option autoImplicit false

private def emitEncoding := fieldEncoding.sum (fieldEncoding.sum ((Encoding.fin 6).sum Encoding.bool))
private def rowEncoding := (Encoding.fin 5).sum ((Encoding.bool.sum emitEncoding).sum ((Encoding.fin 3).sum Encoding.bool))
private def writerEncoding := (Encoding.fin 5).sum (Encoding.bool.sum rowEncoding)
private def bodyMachine := StackProgram.compile writer writerEncoding

def program := seq writer (StackWords.transfer (k:=8) 1 0)
def encoding := writerEncoding.sum (Encoding.fin 3)
def machine := StackProgram.compile program encoding

theorem stack_run (f : SAT.CNF) : let L := (SAT.encode f).length
    ∃ n out, n ≤ 185*(L+1)^2 ∧ StackMachine.runInput machine n (SAT.encode f) = some (true,out)
      ∧ out 0 = directory f := by
  let w := SAT.encode f
  let L := w.length
  let dir := directory f
  let mid := state [] dir.reverse L 0 0 0 0
  obtain ⟨t,ht,run⟩ := writer_run f
  change t ≤ 60*(L+1)^2 at ht
  have init (s : StackMachine.Machine) (h : s.stacks=8) :
      HEq (StackMachine.initial s w).registers (state w [] 0 0 0 0 0) := by
    cases s with
    | mk n b q c =>
      change n=8 at h
      subst n
      apply heq_of_eq
      funext i; fin_cases i <;> rfl
  have raw : StackMachine.runInput bodyMachine t w = some (true,mid) := by
    change StackMachine.run bodyMachine t ⟨_,(StackMachine.initial bodyMachine w).registers⟩ = _
    rw [eq_of_heq (init bodyMachine rfl)]
    exact compile_exec _ run
  have len := StackMachine.runInput_length_le bodyMachine t w (true,mid) raw 1
  change dir.reverse.length ≤ L+t at len
  rw [List.length_reverse] at len
  have flush := StackWords.exec_transfer (k:=8) 1 0 (by decide) mid
  have all := exec_seq _ _ run flush
  let last := StackMachine.set (StackMachine.set mid 1 []) 0 ((mid 1).reverse++mid 0)
  refine ⟨t+(2*(mid 1).length+2),last,?_,?_,?_⟩
  · change t+(2*dir.reverse.length+2) ≤ 185*(L+1)^2
    rw [List.length_reverse]
    nlinarith only [len,ht,Nat.zero_le L,Nat.zero_le (L^2)]
  · change StackMachine.run machine _ ⟨_,(StackMachine.initial machine w).registers⟩ = _
    rw [eq_of_heq (init machine rfl)]
    exact compile_exec _ all
  · change dir.reverse.reverse ++ [] = dir
    simp

theorem tape_run (f : SAT.CNF) : let L := (SAT.encode f).length
    ∃ t tape, t ≤ 1400000*(L+1)^4 ∧ Complexity.runInput (StackCompile.compile machine) t (SAT.encode f)
      = some (true,tape) ∧ tape.output = directory f := by
  let L := (SAT.encode f).length
  obtain ⟨u,out,hu,hr,hw⟩ := stack_run f
  obtain ⟨t,tape,ht,h,ho⟩ := StackCompile.simulate machine u (SAT.encode f) _ hr
  refine ⟨t,tape,ht.trans ?_,h,ho.trans hw⟩
  change u ≤ 185*(L+1)^2 at hu
  change 2*L+2*8+9+u*(4*((8+1)*(L+u+1)+1)+13) ≤ 1400000*(L+1)^4
  calc
    _ ≤ 2*L+2*8+9+185*(L+1)^2*(4*((8+1)*(L+185*(L+1)^2+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueAddressMachine
