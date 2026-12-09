/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantBinaryReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantBinaryReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The total schedule transducer compiles to the binary single-tape model, discharging the uniformity premise of the dense-CNF to physical-grid many-one reduction. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantScheduleOutput
import D5.S3.Geometry.AngularReadouts.KleinOctantScheduleHeader

namespace D5.S3.Geometry.AngularReadouts.KleinOctantBinaryReduction
set_option autoImplicit false
open Complexity StackProgram KleinOctantLinearCounters KleinOctantScheduleInit KleinOctantScheduleHeader
open KleinOctantPositionTests KleinOctantScheduleOutput KleinOctantDimensionSchedule

private def reject : Code := ⟨_,StackWords.clear 0,Encoding.bool⟩
def writer := header.branch outputCode reject

/-- Count primitive stack instructions on all binary strings, including malformed headers. -/
theorem exec_writer (xs : Word) : ∃ t regs, t≤7000000020*(xs.length+1)^4 ∧
    Exec writer.prog writer.prog.start (raw xs 0 0) t (true,regs) ∧ regs 0=fromHeader xs := by
  obtain ⟨t,c,n,tail,ok,ht,short,parse,cert⟩ := exec_header xs
  cases ok with
  | false =>
    have clear := StackWords.exec_clear (k:=12) 0 (raw tail c n)
    have run := branch_exec header outputCode reject parse clear
    refine ⟨_,_,?_,run,?_⟩
    · change t+(tail.length+2)≤_
      ring_nf
      omega
    · rw [StackMachine.set_same]
      exact cert.symm
  | true =>
    obtain ⟨eq,rfl⟩ : xs=dimensions c n ∧ tail=[] := cert
    rw [raw_empty] at parse
    obtain ⟨s,r,hs,h,word⟩ := exec_output c n
    have run := branch_exec header outputCode reject parse h
    refine ⟨_,_,?_,run,?_⟩
    · have size : xs.length=c+n+2 := by rw [eq]; simp [dimensions]; omega
      rw [←size] at hs
      ring_nf
      omega
    · rw [eq,encoded]
      exact word

def machine := StackProgram.compile writer.prog writer.enc

set_option maxRecDepth 4096 in
theorem header_polytime : PolyTime fromHeader := by
  apply StackCompile.polyTime_of_stack machine (fun L => 7000000020*(L+1)^4) (PolynomialBound.power 7000000020 4)
  intro xs
  obtain ⟨t,r,ht,run,out⟩ := exec_writer xs
  refine ⟨t,r,ht,?_,out⟩
  have init : (StackMachine.initial machine xs).registers=raw xs 0 0 := by funext j; fin_cases j <;> rfl
  unfold StackMachine.runInput
  change StackMachine.run machine t ⟨machine.start,(StackMachine.initial machine xs).registers⟩=_
  rw [init]
  exact compile_exec _ run

theorem compiler_polytime : PolyTime KleinOctantBinaryCNF.compile := compiler_of_header header_polytime

/-- A polynomial-time many-one reduction on finite binary words. -/
theorem reduction : PolyRed KleinOctantBinaryCNF.sourceLanguage KleinOctantBinaryGrid.language :=
  reduction_of_header header_polytime


end D5.S3.Geometry.AngularReadouts.KleinOctantBinaryReduction
