/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationEmitterTime
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCalibrationEmitterTime
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compose a polynomial-time producer of metadata and clauses with the actual calibration machine. In particular every fixed clause program can be calibrated with input-dependent numerical expressions at polynomial cost on the original input. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationPackedMachine
import D5.S0.Computability.BinaryMachine.StackTableauMachineBounds

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationEmitterTime
open Complexity StackTableauEmitter
open KleinOctantSATCalibrationPackedMachine (packed machine tape_run)
open KleinOctantSATMajorityCalibration (formula)
set_option autoImplicit false

theorem polyTime_of_packed (f : Word → SAT.CNF) (k h : Word → ℕ)
    (source : PolyTime (fun x => packed (f x) (k x) (h x))) :
    PolyTime (fun x => SAT.encode (formula (f x) (k x) (h x))) := by
  obtain ⟨first,c,e,hf⟩ := source
  let second := StackCompile.compile machine
  apply StackCompile.polyTime_of_stack (TapeToStacks.compositionMachine first second)
    (compositionBound c e 500000 4) (polynomialBound_compositionBound ..)
  intro x
  obtain ⟨u,mid,hu,firstRun,out⟩ := hf x
  obtain ⟨v,endTape,hv,secondRun,result⟩ := tape_run (f x) (k x) (h x)
  change mid.output=packed (f x) (k x) (h x) at out
  rw [←out] at secondRun hv
  obtain ⟨t,ht,joined⟩ := TapeToStacks.run_compositionMachine first second u v x mid endTape firstRun secondRun
  have len := runInput_output_length_le first u x (true,mid) firstRun
  change mid.output.length≤x.length+2*u at len
  have bound := powerBound_mono 500000 4 (show mid.output.length≤x.length+2*powerBound c e x.length by omega)
  have vbound : v≤powerBound 500000 4 mid.output.length := by simpa only [powerBound_eq,Nat.add_comm 1] using hv
  refine ⟨t,TapeToStacks.regs endTape.output [] [],?_,joined,?_⟩
  · unfold compositionBound
    omega
  · exact (TapeToStacks.regs_zero endTape.output [] []).trans result

def packProgram (f : ClauseProgram 1) (k h : NumExpr 1) : ClauseProgram 1 :=
  .seq (.clause [⟨k,false⟩,⟨h,false⟩]) f

theorem polyTime_program (f : ClauseProgram 1) (k h : NumExpr 1) :
    PolyTime (fun x => let env : Env 1 := fun _ => x.length
      SAT.encode (formula (f.emit x env) (k.eval env) (h.eval env))) := by
  exact polyTime_of_packed (fun x => f.emit x (fun _ => x.length))
    (fun x => k.eval (fun _ => x.length)) (fun x => h.eval (fun _ => x.length))
    (polyTime_emitter (packProgram f k h))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationEmitterTime
