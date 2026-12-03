import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Distances.RationalWindowOrder
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.Distances.RationalWindowOrder
open _root_.D5.S3.Geometry.Distances.RationalWindowOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

open Matrix
open _root_.D5.S3.Geometry.Distances.PellRotationSeparation (pair)

abbrev inputSig : Signature := SingleDependentReadout.signature ℕ Vec Vec
def inputActual : Realization inputSig := realize inputSig (fun _ _ x => x) (fun e => nomatch e)
def inputErased : Realization inputSig := realize inputSig (fun _ _ _ => 0) (fun e => nomatch e)
private theorem inputDependence : ObservationalDependence inputSig inputActual := by
  intro _
  refine ⟨1,(fun _ => 0),(fun _ => 1),?_⟩
  intro e
  have := congrFun e (0 : Fin 1)
  norm_num [inputActual,realize] at this

abbrev inputArena : Arena where
  signature := inputSig
  Law R := ∀ {n : ℕ} (u v : Vec n) (_hk : u ⬝ᵥ v≠0),
    (∀ x : Vec n, x≠0 →
      energy u v (R.readout () n x) - energy v u x =
        (u ⬝ᵥ v)^2 / ((u ⬝ᵥ u)*(v ⬝ᵥ v)*(x ⬝ᵥ x)) *
        ((u ⬝ᵥ x)^2/(u ⬝ᵥ u) - (v ⬝ᵥ x)^2/(v ⬝ᵥ v))) ∧
    ((∃ x : Vec n, x≠0 ∧ 0 < energy u v x ∧ energy u v x = energy v u x) ↔
      IsSquare ((u ⬝ᵥ u)/(v ⬝ᵥ v)))

private theorem inputFails : ¬ inputArena.Law inputErased := by
  intro h
  have hk : ray 1 0 ⬝ᵥ ray 1 0 ≠ 0 := by norm_num [ray,dotProduct,Fin.sum_univ_two]
  have hx : ray 1 0 ≠ 0 := by
    intro e
    have := congrFun e (0 : Fin 2)
    norm_num [ray] at this
  have eq := (h (ray 1 0) (ray 1 0) hk).1 (ray 1 0) hx
  norm_num [inputErased,realize,energy,project,ray,dotProduct,Fin.sum_univ_two,Pi.zero_apply] at eq
  change (0:ℚ)*0/(0*0+0*0)-1=0 at eq
  norm_num at eq

def inputEvidence : Registration inputArena (type_of% (@rational_order)) where
  actual := inputActual
  bridge := Iff.rfl
  variation := ⟨@rational_order,inputErased,inputFails⟩
  sensitivity := SingleDependentReadout.sensitivity inputArena.Law inputActual inputErased inputFails
  dependence := inputDependence

def inputRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_order) (Realization inputSig) Unit Unit where
  unitName := `D5.S3.Geometry.Distances.RationalWindowOrder.rational_order.audit
  realizationName := `Reg.D5.S3.Geometry.Distances.RationalWindowOrder.inputEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨inputArena⟩
  objectArena := .source ⟨inputArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source inputArena ⟨inputEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize inputSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the input.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Distances.RationalWindowOrder
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","body","body","fn","arg","fn","arg","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev coordinateSig : Signature := SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ)
def coordinateActual : Realization coordinateSig := realize coordinateSig (fun _ _ x => x) (fun e => nomatch e)
def coordinateErased : Realization coordinateSig := realize coordinateSig (fun _ _ _ => 0) (fun e => nomatch e)
private theorem coordinateDependence : ObservationalDependence coordinateSig coordinateActual := by
  intro _
  refine ⟨(),0,1,?_⟩
  norm_num [coordinateActual,realize]

abbrev coordinateArena : Arena where
  signature := coordinateSig
  Law R :=
    (∀ a b : ℤ, a≠0 ∨ b≠0 →
      1/(4*(height a b:ℚ)) ≤ |gap (R.readout () () a) b|) ∧
    (∀ j : ℕ, let (a,b) := pair j
      IsCoprime a b ∧ (j:ℤ)+1 ≤ height a b ∧
      gap a b = (-1:ℚ)^j/(4*(height a b:ℚ)))

private theorem coordinateFails : ¬ coordinateArena.Law coordinateErased := by
  intro h
  have e := h.1 1 0 (Or.inl one_ne_zero)
  norm_num [coordinateErased,realize,gap,height,energy,project,ray,dotProduct,Fin.sum_univ_two] at e

def coordinateEvidence : Registration coordinateArena (type_of% (@sharp_half_step)) where
  actual := coordinateActual
  bridge := Iff.rfl
  variation := ⟨@sharp_half_step,coordinateErased,coordinateFails⟩
  sensitivity := SingleDependentReadout.sensitivity coordinateArena.Law coordinateActual coordinateErased coordinateFails
  dependence := coordinateDependence

def coordinateRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_half_step) (Realization coordinateSig) Unit Unit where
  unitName := `D5.S3.Geometry.Distances.RationalWindowOrder.sharp_half_step.audit
  realizationName := `Reg.D5.S3.Geometry.Distances.RationalWindowOrder.coordinateEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨coordinateArena⟩
  objectArena := .source ⟨coordinateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coordinateArena ⟨coordinateEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coordinateSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the coordinate.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Distances.RationalWindowOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn","arg","body","body","body","arg","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Distances.RationalWindowOrder
