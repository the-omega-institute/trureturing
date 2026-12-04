import Reg.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
import D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary
open _root_.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
open _root_.D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary
open _root_.Reg.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open Finset Complex
open scoped ComplexConjugate

abbrev coalescedArena : Arena where
  signature := comparisonSignature
  Law observer := coalescedLaw (observer.readout () ())

private theorem erased_coalesced_fails : ¬coalescedArena.Law erased := by
  intro law
  let p : Fin 1 → ℝ := fun _ => 1
  let z : Fin 1 → ℂ := fun _ => -1
  let q : Fin 3 → ℝ := ![1,0,0]
  have model : ∑ i,q i=1 := by simp [q,Fin.sum_univ_three]
  have b := (law q model).1 p z (by simp [z]) (by norm_num [p]) (by simp [p])
  have bound := b.1
  change |(∑ i,p i*normSq (vanish 1 1 (z i)))-(-2*(conj (1*1:ℂ)*(0-0)).re)|≤_ at bound
  norm_num [p,z,q,discrepancy,vanish,moment,anchor,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Fin.sum_univ_three] at bound

def coalescedEvidence : Registration coalescedArena (type_of% (@coalesced_positive_budget)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@coalesced_positive_budget, erased, erased_coalesced_fails⟩
  sensitivity := SingleDependentReadout.sensitivity coalescedArena.Law measured erased erased_coalesced_fails
  dependence := registrationEvidence.dependence

def coalescedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coalesced_positive_budget) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary.coalesced_positive_budget.audit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary.coalescedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨coalescedArena⟩
  objectArena := .source ⟨coalescedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coalescedArena ⟨coalescedEvidence⟩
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
    owner := `D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary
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

end Reg.D5.S3.Weil.CayleyLaguerre.CayleyPositiveMomentBoundary
