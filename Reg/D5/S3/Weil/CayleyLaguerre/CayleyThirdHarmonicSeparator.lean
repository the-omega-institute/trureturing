import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
open _root_.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open Finset

abbrev comparisonSignature := SingleDependentReadout.signature Unit (fun _ => Observation)
  (fun _ => ℂ)
def measured : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ p => reading p) (fun e => nomatch e)
def erased : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ _ => 0) (fun e => nomatch e)

open Complex
open scoped ComplexConjugate
private theorem depends : ObservationalDependence comparisonSignature measured := by
  intro _
  let a : Observation := ⟨1, fun _ => 1, fun _ => 1⟩
  let b : Observation := ⟨1, fun _ => 1, fun _ => -1⟩
  refine ⟨(),a,b,?_⟩
  change reading a ≠ reading b
  norm_num [reading,moment,a,b]

abbrev comparisonArena : Arena where
  signature := comparisonSignature
  Law observer := separatorLaw (observer.readout () ())

private def up : ℂ := ⟨-3/5,4/5⟩
private def down : ℂ := ⟨-3/5,-4/5⟩
private def w : Fin 3 → ℝ := ![3/8,5/16,5/16]

private theorem erased_fails : ¬comparisonArena.Law erased := by
  change ¬separatorLaw (fun _ => 0)
  intro law
  let z := fun j => -(anchor up down j)
  have uu : up*conj up=1 := by apply Complex.ext <;> norm_num [up,Complex.mul_re,Complex.mul_im]
  have vv : down*conj down=1 := by apply Complex.ext <;> norm_num [down,Complex.mul_re,Complex.mul_im]
  have units (i : Fin 3) : z i*conj (z i)=1 := by fin_cases i <;> simp [z,anchor,uu,vv]
  have one : moment w z 1=moment w (anchor up down) 1 := by
    apply Complex.ext <;> norm_num [moment,w,z,anchor,up,down,Fin.sum_univ_three,Complex.mul_re,Complex.mul_im]
  have two : moment w z 2=moment w (anchor up down) 2 := by simp [moment,z]
  have bad := (law.1 w z w up down units uu vv rfl one two).1
  change (-2*(conj (up*down)*(0-0)).re:ℝ) = ∑ i,w i*normSq (vanish up down (z i)) at bad
  norm_num [vanish,w,z,anchor,up,down,Fin.sum_univ_three,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at bad


def registrationEvidence : Registration comparisonArena (type_of% (@cayley_third_harmonic_separator)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@cayley_third_harmonic_separator, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity comparisonArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cayley_third_harmonic_separator) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator.cayley_third_harmonic_separator.audit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨comparisonArena⟩
  objectArena := .source ⟨comparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source comparisonArena ⟨registrationEvidence⟩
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
    owner := `D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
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

abbrev transferArena : Arena where
  signature := comparisonSignature
  Law observer := transferLaw (observer.readout () ())

private theorem erased_transfer_fails : ¬transferArena.Law erased := by
  intro h
  let p : Fin 1 → ℝ := fun _ => 1
  let z : Fin 1 → ℂ := fun _ => -1
  let q : Fin 3 → ℝ := ![1,0,0]
  have bad := h.1 p z q 1 1 (by simp [z]) (by simp) (by simp)
  change (∑ i,p i*normSq (vanish 1 1 (z i)))-(-2*(conj (1*1:ℂ)*(0-0)).re) = _ at bad
  norm_num [lowerOne,lowerTwo,discrepancy,moment,vanish,p,z,q,anchor,Fin.sum_univ_three,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at bad


def transferEvidence : Registration transferArena (type_of% (@cayley_moment_error_transfer)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@cayley_moment_error_transfer, erased, erased_transfer_fails⟩
  sensitivity := SingleDependentReadout.sensitivity transferArena.Law measured erased erased_transfer_fails
  dependence := depends

def transferAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cayley_moment_error_transfer) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator.cayley_moment_error_transfer.audit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator.transferEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨transferArena⟩
  objectArena := .source ⟨transferArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transferArena ⟨transferEvidence⟩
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
    owner := `D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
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

end Reg.D5.S3.Weil.CayleyLaguerre.CayleyThirdHarmonicSeparator
