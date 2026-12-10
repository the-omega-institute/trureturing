/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedSourceHardness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedSourceHardness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Discharge the source-time hypothesis on all binary words. Obtain a polynomial-time many-one reduction from SAT to positivity of the paired signed file, preserving the satisfying assignment count at unit external weights. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedSourceTotal

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedSourceHardness
open Complexity StackProgram
open SAT (CNF encode)
open KleinOctantSATFirstTrueSourceReduction (source target)
open KleinOctantSATFirstTruePairReadout (interpret positive)
open KleinOctantSATFirstTrueBijection (Sat)
set_option autoImplicit false

noncomputable def machine := compile KleinOctantSATSignedSourceTotal.program KleinOctantSATSignedSourceTotal.encoding

theorem tape_run (w : Word) : let L := w.length
    ∃ t tape, t≤50000000*(L+1)^6 ∧ runInput (StackCompile.compile machine) t w=some (true,tape) ∧
      tape.output=source w ∧ (SAT.decode w=none → t≤100000*(L+1)^2) := by
  let L := w.length
  obtain ⟨u,r,hu,exec,out,tiny⟩ := KleinOctantSATSignedSourceTotal.run w
  have stack : StackMachine.runInput machine u w=some (true,r) := compile_exec _ exec
  obtain ⟨t,tape,ht,run,output⟩ := StackCompile.simulate machine u w _ stack
  change t≤2*L+2*15+9+u*(4*(16*(L+u+1)+1)+13) at ht
  change ∃ t tape, t≤50000000*(L+1)^6 ∧ runInput (StackCompile.compile machine) t w=some (true,tape) ∧
    tape.output=source w ∧ (SAT.decode w=none → t≤100000*(L+1)^2)
  refine ⟨t,tape,ht.trans ?_,run,output.trans out,fun bad => ht.trans ?_⟩
  · change u≤840*(L+1)^3 at hu
    calc
      _≤2*L+2*15+9+840*(L+1)^3*(4*(16*(L+840*(L+1)^3+1)+1)+13) := by gcongr
      _≤_ := by ring_nf; omega
  · have small : u≤16*L+19 := tiny bad
    calc
      _≤2*L+2*15+9+(16*L+19)*(4*(16*(L+(16*L+19)+1)+1)+13) := by gcongr
      _≤_ := by ring_nf; omega

theorem source_polyTime : PolyTime source := by
  refine ⟨StackCompile.compile machine,50000000,6,fun w => ?_⟩
  obtain ⟨t,tape,ht,run,out,_⟩ := tape_run w
  exact ⟨t,tape,ht,run,out⟩

theorem target_polyTime : PolyTime target := TransducerPair.polyTime_pair
  (polyTime_comp KleinOctantSATBipyramidHardness.reduce_polytime
    (polyTime_comp KleinOctantSATPathGraphTransducer.polyTime source_polyTime)) KleinOctantSATFirstTrueTotalProjection.polyTime

theorem sat_to_positive : PolyRed SAT.SAT positive := ⟨target,target_polyTime,KleinOctantSATFirstTrueSourceReduction.decision⟩

theorem np_hard : NPHard positive := sat_np_hard.of_reduction sat_to_positive

theorem unit_count (f : CNF) : interpret (fun _ _ => 1) (target (encode f))=some (Fintype.card (Sat f) : ℚ) := by
  rw [KleinOctantSATFirstTrueSourceReduction.weighted,KleinOctantSATFirstTrueTapeReadout.count_at_one]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedSourceHardness
