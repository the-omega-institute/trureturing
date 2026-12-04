import D5.S3.Weil.CayleyLaguerre.CayleyFixedAnchorWeights
import Reg.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Weil.CayleyLaguerre.CayleyFixedAnchorWeights
open _root_.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
open _root_.D5.S3.Weil.CayleyLaguerre.CayleyFixedAnchorWeights
open _root_.Reg.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open Finset Complex
open scoped ComplexConjugate

abbrev fixedArena : Arena where
  signature := comparisonSignature
  Law observer := fixedAnchorLaw (observer.readout () ())

private theorem erased_fixed_fails : ¬fixedArena.Law erased := by
  intro law
  let u : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
  have root : u^2+u+1=0 := by
    have sq := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
    apply Complex.ext <;> simp [u,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith only [sq]
  have U : u*conj u=1 := by
    have sq := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
    apply Complex.ext <;> simp [u,Complex.mul_re,Complex.mul_im] <;> nlinarith only [sq]
  have V : u^2*conj (u^2)=1 := by rw [map_pow,←mul_pow,U,one_pow]
  let q : Fin 3 → ℝ := ![1,0,0]
  let p : Fin 1 → ℝ := fun _ => 1
  let z : Fin 1 → ℂ := fun _ => -1
  have zero : fixedErrorLaw (erased.readout () ()) q u (u^2) 0 0 := ((law.1 q u (u^2) (by simp [q,Fin.sum_univ_three]) U V).2.1).mpr ⟨root,rfl⟩
  have b := zero p z (by simp [z]) (by simp [p])
  have vanish_eq : vanish u (u^2) (-1)= -2 := by
    unfold vanish
    linear_combination (-2*u)*root
  change |(∑ i,p i*normSq (vanish u (u^2) (z i)))-(-2*(conj (u*u^2)*(0-0)).re)|≤_ at b
  norm_num [p,z,vanish_eq,Complex.normSq_apply] at b

def fixedEvidence : Registration fixedArena (type_of% (@fixed_anchor_moment_sensitivity)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@fixed_anchor_moment_sensitivity, erased, erased_fixed_fails⟩
  sensitivity := SingleDependentReadout.sensitivity fixedArena.Law measured erased erased_fixed_fails
  dependence := registrationEvidence.dependence

def fixedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_anchor_moment_sensitivity) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Weil.CayleyLaguerre.CayleyFixedAnchorWeights.fixed_anchor_moment_sensitivity.audit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.CayleyFixedAnchorWeights.fixedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨fixedArena⟩
  objectArena := .source ⟨fixedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixedArena ⟨fixedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature (fun _ _ p => reading p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the third complex Fourier moment of a weighted phase observation.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.CayleyLaguerre.CayleyFixedAnchorWeights
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.CayleyLaguerre.CayleyFixedAnchorWeights
