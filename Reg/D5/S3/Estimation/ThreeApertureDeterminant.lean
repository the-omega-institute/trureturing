import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.ThreeApertureDeterminant
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Estimation.ThreeApertureDeterminant
open _root_.D5.S3.Estimation.ThreeApertureDeterminant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit Finset

abbrev calibrationSig : Signature := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
def calibrationActual : Realization calibrationSig := realize calibrationSig (fun _ _ x => x) (fun x => nomatch x)
def calibrationErased : Realization calibrationSig := realize calibrationSig (fun _ _ _ => 0) (fun x => nomatch x)
private theorem calibrationDependence : ObservationalDependence calibrationSig calibrationActual := by
  intro _
  refine ⟨(),0,1,?_⟩
  norm_num [calibrationActual,realize]

abbrev calibrationArena : Arena where
  signature := calibrationSig
  Law R := ∀ {n : ℕ} (w y : Fin n → ℝ) (a d : ℝ)
    (_hw : ∀ i,0≤w i) (_hy : ∀ i,0≤y i) (_mass : ∑ i,w i=1) (_ha : 0<a) (_hd : 0<d),
    determinant w y (R.readout () () a) d = (1-marginal w y a)*d^2/2*
      (∑ i,∑ j,(w i*factor (y i) a d)*(w j*factor (y j) a d)*(y i-y j)^2) ∧
    (0<determinant w y a d ↔ ∃ i j,0<w i ∧ 0<w j ∧ 0<y i ∧ 0<y j ∧ y i≠y j)

private theorem calibrationFails : ¬calibrationArena.Law calibrationErased := by
  intro h
  let w (_ : Fin 2) : ℝ := 1/2
  let y (i : Fin 2) : ℝ := if i=0 then 1 else 2
  have hh := (@h 2 w y 1 1 (by intro i; norm_num [w]) (by intro i; fin_cases i <;> norm_num [y])
    (by norm_num [w,Fin.sum_univ_two]) (by norm_num) (by norm_num)).1
  norm_num [calibrationErased,realize,determinant,marginal,factor,Fin.sum_univ_two,w,y] at hh

def calibrationEvidence : Registration calibrationArena (type_of% (@determinant_calibration)) where
  actual := calibrationActual
  bridge := Iff.rfl
  variation := ⟨@determinant_calibration,calibrationErased,calibrationFails⟩
  sensitivity := SingleDependentReadout.sensitivity calibrationArena.Law calibrationActual calibrationErased calibrationFails
  dependence := calibrationDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@determinant_calibration) (Realization calibrationSig) Unit Unit where
  unitName := `D5.S3.Estimation.ThreeApertureDeterminant.determinant_calibration.audit
  realizationName := `Reg.D5.S3.Estimation.ThreeApertureDeterminant.calibrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨calibrationArena⟩
  objectArena := .source ⟨calibrationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source calibrationArena ⟨calibrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize calibrationSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for a : ℝ.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.ThreeApertureDeterminant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","fn","arg","fn","arg","fn","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Estimation.ThreeApertureDeterminant
