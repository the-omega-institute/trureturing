/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTapeReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTapeReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decode the actual output tape into the rational substitution and evaluate the resulting face polynomial at one. The value counts assignments on the occurring variables, and positivity is equivalent to satisfiability. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTotalProjection
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueWords
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionLength

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTapeReadout
open Complexity SAT MvPolynomial
open KleinOctantSATFirstTrueSignedFile (mesh Address polynomial replacement)
open KleinOctantSATFirstTrueProjectionDirectory (directory lookup lookup_directory)
open KleinOctantSATFirstTrueCircuit (modelSum Label)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATFirstTrueTotalProjection (output machine)
open scoped Classical
set_option autoImplicit false

noncomputable def projected (f : CNF) (bits : Complexity.Word) : MvPolynomial (Label f) ℚ :=
  bind₁ (fun p : Address (mesh f) => OmegaMatching.leaf ((lookup f bits p).getD (.inr 0))) (polynomial (mesh f))

theorem valid_output (f : CNF) : output (encode f)=directory f := by
  simp [output,KleinOctantSATFirstTrueSourceProjection.generate,KleinOctantSATFirstTrueSourceProjection.assemble_eq]

theorem nonempty_directory (f : CNF) : 120≤(directory f).length := by
  rw [←KleinOctantSATFirstTrueProjectionBlocks.directory_eq]
  unfold KleinOctantSATFirstTrueProjectionBlocks.assembleBlocks
  apply (KleinOctantSATFirstTrueProjectionLength.block_length ..).symm ▸ Nat.le_add_left 120 _

theorem empty_iff (w : Complexity.Word) : output w=[] ↔ SAT.decode w=none := by
  cases h : SAT.decode w with
  | none => simp [output,KleinOctantSATFirstTrueSourceProjection.generate,h]
  | some f =>
    obtain rfl := KleinOctantListCodec.decode_iff.mp h
    rw [valid_output]
    have size := nonempty_directory f
    have ne : directory f≠[] := by intro empty; rw [empty] at size; contradiction
    simp [ne]

theorem projected_output (f : CNF) : projected f (output (encode f))=modelSum f := by
  simpa only [projected,valid_output,lookup_directory,Option.getD_some,Function.comp_def] using
    KleinOctantSATFirstTrueSignedFile.projection f

theorem count_at_one (f : CNF) : MvPolynomial.eval (fun _ => (1 : ℚ)) (modelSum f) = Fintype.card (Sat f) := by
  simp [modelSum]

theorem models_nonempty (f : CNF) : Nonempty (Sat f) ↔ Satisfiable f :=
  (KleinOctantSATFirstTrueTable.accepts_iff f).symm.trans (KleinOctantSATFirstTrueWords.output_iff f)

theorem positive_iff (f : CNF) : 0 < MvPolynomial.eval (fun _ => (1 : ℚ)) (projected f (output (encode f))) ↔
    Satisfiable f := by
  rw [projected_output,count_at_one,←models_nonempty,←Fintype.card_pos_iff]
  exact_mod_cast Iff.rfl

/-- The quantified circuit substitution is read from the output of this actual bounded run. -/
theorem physical_readout (f : CNF) :
    ∃ t tape, t≤62000000000*((encode f).length+1)^4 ∧
      Complexity.runInput (StackCompile.compile machine) t (encode f)=some (true,tape) ∧
      (∀ p, lookup f tape.output p=some (replacement f p)) ∧ projected f tape.output=modelSum f ∧
      MvPolynomial.eval (fun _ => (1 : ℚ)) (projected f tape.output)=Fintype.card (Sat f) := by
  obtain ⟨t,tape,ht,h,out,_⟩ := KleinOctantSATFirstTrueTotalProjection.tape_run (encode f)
  refine ⟨t,tape,ht,h,?_,?_,?_⟩
  · intro p; rw [out,valid_output,lookup_directory]
  · rw [out,projected_output]
  · rw [out,projected_output,count_at_one]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTapeReadout
