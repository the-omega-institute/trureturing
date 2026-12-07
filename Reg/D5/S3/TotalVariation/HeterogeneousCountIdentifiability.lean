import LeanInformationAuditInterface.Contract.Registration
import D5.S3.TotalVariation.HeterogeneousCountIdentifiability
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.TotalVariation.HeterogeneousCountIdentifiability
open _root_.D5.S3.TotalVariation.HeterogeneousCountIdentifiability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit Finset
universe u

abbrev paritySig := UniverseSingleReadout.signature (Type u) (fun I => Finset I → ℝ) (fun I => Finset I → ℝ)
def parityActual : Realization paritySig.{u} := realize paritySig (fun _ _ w => w) (fun e => nomatch e)
def parityErased : Realization paritySig.{u} := realize paritySig (fun _ _ _ _ => 0) (fun e => nomatch e)
private theorem parityDependence : ObservationalDependence paritySig.{u} parityActual := by
  intro _
  refine ⟨ULift.{u} Unit,fun _ => 0,fun _ => 1,?_⟩
  intro h
  have p := congrFun h ∅
  norm_num [parityActual,realize] at p

abbrev parityArena : Arena where
  signature := paritySig.{u}
  Law R := ∀ {I : Type u} [Fintype I] [DecidableEq I] (δ : I → ℝ) (w : Finset I → ℝ),
    observed δ (R.readout () I w) (-1)=w univ * ∏ i,(-2*δ i)

private theorem parityFails : ¬parityArena.{u}.Law parityErased := by
  intro h
  have erased := @h (ULift.{u} Unit) inferInstance inferInstance (fun _ => 1) (fun _ => 1)
  norm_num [parityErased,realize,observed] at erased

abbrev statSig := UniverseSingleReadout.signature (Type u) (fun _ => ℕ → ℝ) (fun _ => ℕ → ℝ)
def statActual : Realization statSig.{u} := realize statSig (fun _ _ f => f) (fun e => nomatch e)
def statErased : Realization statSig.{u} := realize statSig (fun _ _ _ _ => 0) (fun e => nomatch e)
private theorem statDependence : ObservationalDependence statSig.{u} statActual := by
  intro _
  refine ⟨ULift.{u} Unit,fun _ => 0,fun _ => 1,?_⟩
  intro h
  have x := congrFun h 0
  norm_num [statActual,realize] at x

abbrev statArena : Arena where
  signature := statSig.{u}
  Law R := ∀ {I : Type u} [Fintype I] [DecidableEq I] (δ : I → ℝ) (f : ℕ → ℝ),
    Identifiable δ (R.readout () I f) ↔
      if ∃ i, δ i=0 then ∀ k, k≤Fintype.card I → f k=f 0
      else if ∀ i j,δ i=δ j then True else ∀ k, k<Fintype.card I → f k=f 0

private theorem statFails : ¬statArena.{u}.Law statErased := by
  intro h
  let I := ULift.{u} Unit
  let δ (_ : I) : ℝ := 0
  let f (k : ℕ) : ℝ := k
  have id : Identifiable δ (fun _ => 0) := by
    intro w v _ _ _
    simp [expectation]
  have conclusion := (@h I inferInstance inferInstance δ f).mp id
  have wrong := (by simpa [δ] using conclusion : ∀ k, k≤Fintype.card I → f k=f 0)
  have := wrong 1 (by simp [I])
  norm_num [f] at this

def evidenceParity : Registration parityArena.{u} (type_of% (@observed_parity.{u})) where
  actual := parityActual
  bridge := Iff.rfl
  variation := ⟨@observed_parity.{u},parityErased,parityFails⟩
  sensitivity := UniverseSingleReadout.sensitivity parityArena.{u}.Law parityActual parityErased parityFails
  dependence := parityDependence

def registrationParity : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@observed_parity.{u}) (Realization paritySig.{u}) Unit Unit where
  unitName := `D5.S3.TotalVariation.HeterogeneousCountIdentifiability.observed_parity.audit
  realizationName := `Reg.D5.S3.TotalVariation.HeterogeneousCountIdentifiability.evidenceParity
  realizationSource := none
  generated := false
  arena := .source ⟨parityArena.{u}⟩
  objectArena := .source ⟨parityArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source parityArena.{u} ⟨evidenceParity⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize paritySig.{u} (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.HeterogeneousCountIdentifiability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def evidenceStatistic : Registration statArena.{u} (type_of% (@count_identifiability.{u})) where
  actual := statActual
  bridge := Iff.rfl
  variation := ⟨@count_identifiability.{u},statErased,statFails⟩
  sensitivity := UniverseSingleReadout.sensitivity statArena.{u}.Law statActual statErased statFails
  dependence := statDependence

def registrationStatistic : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@count_identifiability.{u}) (Realization statSig.{u}) Unit Unit where
  unitName := `D5.S3.TotalVariation.HeterogeneousCountIdentifiability.count_identifiability.audit
  realizationName := `Reg.D5.S3.TotalVariation.HeterogeneousCountIdentifiability.evidenceStatistic
  realizationSource := none
  generated := false
  arena := .source ⟨statArena.{u}⟩
  objectArena := .source ⟨statArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source statArena.{u} ⟨evidenceStatistic⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize statSig.{u} (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.TotalVariation.HeterogeneousCountIdentifiability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.TotalVariation.HeterogeneousCountIdentifiability
