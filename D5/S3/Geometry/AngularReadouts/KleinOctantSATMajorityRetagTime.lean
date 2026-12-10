/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajorityRetagTime
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajorityRetagTime
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compile the two-stack directory rewriter to one tape and bound its total running time on all words. Compose it with the verified mesh and signed-directory generators. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityRetagMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityRetagTime
open Complexity StackProgram
open KleinOctantSATMajorityDirectory (scan target)
open KleinOctantSATMajorityRetagMachine (writer encoding state)
open KleinOctantSATFirstTrueSourceReduction (source)
set_option autoImplicit false

def machine := compile writer encoding

theorem stack_run (w : Word) : StackMachine.runInput machine (3*w.length+(scan 0 w).length+4) w=
    some (true,state (scan 0 w) []) :=
  compile_exec _ (KleinOctantSATMajorityRetagMachine.run w)

theorem tape_run (w : Word) : ∃ t tape,t≤240*(w.length+1)^2 ∧
    runInput (StackCompile.compile machine) t w=some (true,tape) ∧ tape.output=scan 0 w := by
  obtain ⟨t,tape,ht,run,out⟩ := StackCompile.simulate machine _ w _ (stack_run w)
  let L := w.length
  let u := 3*L+(scan 0 w).length+4
  have lim : u≤4*L+4 := by
    have len := KleinOctantSATMajorityWordReduction.retag_size 0 w
    dsimp [u,L]; omega
  change t≤2*L+2+9+u*(4*(2*(L+u+1)+1)+13) at ht
  refine ⟨t,tape,ht.trans ?_,run,out⟩
  change _≤240*(L+1)^2
  calc
    _≤2*L+2+9+(4*L+4)*(4*(2*(L+(4*L+4)+1)+1)+13) := by gcongr
    _≤_ := by ring_nf; omega

theorem polyTime : PolyTime (scan 0) := by
  exact ⟨StackCompile.compile machine,240,2,tape_run⟩

theorem target_polyTime : PolyTime target := by
  have faces := polyTime_comp KleinOctantSATBipyramidHardness.reduce_polytime
    (polyTime_comp KleinOctantSATPathGraphTransducer.polyTime KleinOctantSATSignedSourceHardness.source_polyTime)
  have directory := polyTime_comp polyTime KleinOctantSATFirstTrueTotalProjection.polyTime
  let mesh := KleinOctantSATBipyramidFiles.reduce ∘ KleinOctantSATPathGraphTransducer.expand ∘ source
  let weights := scan 0 ∘ KleinOctantSATFirstTrueTotalProjection.output
  have form : target=(fun w => pairWords (mesh w) (weights w)) := by
    funext w
    unfold target KleinOctantSATFirstTrueSourceReduction.target
    rw [StackPair.decodePair_pairWords]
    rfl
  rw [form]
  exact TransducerPair.polyTime_pair faces directory

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityRetagTime
