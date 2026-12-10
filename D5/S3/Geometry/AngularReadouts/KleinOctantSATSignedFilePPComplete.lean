/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedFilePPComplete
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedFilePPComplete
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reduce every fair-coin PP language to strict-majority CNF in polynomial time on the binary single-tape model, then to signed ternary face-file positivity. Combine with the fixed fair-coin verifier to establish PP-completeness. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCoinEmitter
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySemanticEquivalence
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityHardness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFilePPComplete
open Complexity StackTableauEmitter
open KleinOctantSATVerifierEmitterBounds (Expr excess polynomial_expr)
open KleinOctantSATFixedCoinEmitter (program)
open KleinOctantSATMajorityWordReduction (language)
open KleinOctantSATFirstTruePairReadout (positive)
open KleinOctantSATSignedFilePP (InPP accepting)
set_option autoImplicit false

def encodeInput (M : Machine) (c e : ℕ) (z : Expr) (x : Word) : Word :=
  let env : Env 1 := fun _ => x.length
  SAT.encode (KleinOctantSATMajorityCalibration.formula ((program M c e z).emit x env)
    (z.eval env) ((excess M c e z).eval env))

theorem polyTime (M : Machine) (c e : ℕ) (z : Expr) : PolyTime (encodeInput M c e z) :=
  KleinOctantSATCalibrationEmitterTime.polyTime_program (program M c e z) z (excess M c e z)

theorem correct (M : Machine) (c e : ℕ) (z : Expr) (x : Word)
    (clock : ∀ w,∃ n b tape,n≤powerBound c e w.length ∧ runInput M n w=some (b,tape)) :
    language (encodeInput M c e z x) ↔
      2^(z.eval fun _ => x.length)<2*accepting M x (z.eval fun _ => x.length) := by
  let k := z.eval (fun _ => x.length)
  let h := KleinOctantSATVerifierMajorityFile.atomCount M c e x k-k
  have eq := KleinOctantSATMajoritySemanticEquivalence.calibrated
    (KleinOctantSATFixedCoinEmitter.correct M c e z x) k h
  simp only [encodeInput,KleinOctantSATVerifierEmitterBounds.eval_excess]
  exact (KleinOctantSATMajoritySemanticEquivalence.majority eq).trans
    (KleinOctantSATVerifierMajorityFile.decision M c e clock x k)

theorem to_majority {L : Language} (inClass : InPP L) : PolyRed L language := by
  obtain ⟨p,M,⟨c,e,clock⟩,decideL⟩ := inClass
  obtain ⟨z,coins⟩ := polynomial_expr p
  refine ⟨encodeInput M c e z,polyTime M c e z,fun x => ?_⟩
  have eq := correct M c e z x clock
  rw [coins] at eq
  exact (decideL x).trans eq.symm

theorem hard {L : Language} (h : InPP L) : PolyRed L positive :=
  (to_majority h).trans KleinOctantSATMajorityHardness.strict_majority_to_positive

theorem complete : InPP positive ∧ ∀ L : Language,InPP L → PolyRed L positive :=
  ⟨KleinOctantSATSignedFilePP.inPP,fun _ => hard⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFilePPComplete
