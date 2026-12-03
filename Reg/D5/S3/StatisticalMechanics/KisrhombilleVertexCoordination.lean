import D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Original-domain registrations for vertex-root distances and coordination. -/

namespace Reg.D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination

open _root_.D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination
open _root_.D5.S3.StatisticalMechanics.KisrhombilleFaceCoordination (Simplex)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit PowerSeries

noncomputable section

abbrev metricSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Simplex) (fun _ => ℕ)

def metricRejected : Realization metricSignature :=
  realize metricSignature (fun _ _ s => distance s + 1) (fun e => nomatch e)

def metricArena : Arena where
  signature := metricSignature
  Law R := ∀ s : Simplex, R.readout () () s = (score s).toNat

private theorem metric_rejected : ¬ metricArena.Law metricRejected := by
  intro h
  have hbad := h root
  change distance root + 1 = (score root).toNat at hbad
  have hactual := distance_formula root
  omega

def metricFamily : Registration metricArena (type_of% (@distance_formula)) where
  actual := realize metricSignature (fun _ _ s => distance s) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨distance_formula, metricRejected, metric_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    metricArena.Law _ metricRejected metric_rejected
  dependence := by
    intro i
    refine ⟨(), root, (0, 1, 0), ?_⟩
    change distance root ≠ distance (0, 1, 0)
    simp only [distance_formula]
    decide

def metricAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@distance_formula) (Realization metricSignature) Type Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination.metricUnit
  realizationName := ``metricFamily
  realizationSource := none
  generated := false
  arena := .source ⟨metricArena⟩
  objectArena := .source ⟨metricArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source metricArena ⟨metricFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize metricSignature (fun _ _ s => distance s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev shellSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def shellRejected : Realization shellSignature :=
  realize shellSignature (fun _ _ n => a n + 1) (fun e => nomatch e)

def shellArena : Arena where
  signature := shellSignature
  Law R := ∀ n : ℕ, R.readout () () n =
      if n = 0 then 1 else if n % 2 = 0 then 6 * n else 12 * n

private theorem shell_rejected : ¬ shellArena.Law shellRejected := by
  intro h
  have hbad := h 0
  change a 0 + 1 = (if (0 : ℕ) = 0 then 1 else _) at hbad
  have hactual : a 0 = 1 := by simpa using shell_formula 0
  simp [hactual] at hbad

def shellFamily : Registration shellArena (type_of% (@shell_formula)) where
  actual := realize shellSignature (fun _ _ n => a n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨shell_formula, shellRejected, shell_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    shellArena.Law _ shellRejected shell_rejected
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change a 0 ≠ a 1
    norm_num [shell_formula]

def shellAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shell_formula) (Realization shellSignature) Type Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination.shellUnit
  realizationName := ``shellFamily
  realizationSource := none
  generated := false
  arena := .source ⟨shellArena⟩
  objectArena := .source ⟨shellArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shellArena ⟨shellFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shellSignature (fun _ _ n => a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev seriesSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def seriesRejected : Realization seriesSignature :=
  realize seriesSignature (fun _ _ n => a n + 1) (fun e => nomatch e)

def seriesArena : Arena where
  signature := seriesSignature
  Law R :=
    (1 - (X : PowerSeries ℤ) ^ 2) ^ 2 *
          (PowerSeries.mk fun n => (R.readout () () n : ℤ)) =
        1 + 12 * X + 10 * X ^ 2 + 12 * X ^ 3 + X ^ 4 ∧
      (1 - (X : PowerSeries ℤ)) * (PowerSeries.mk fun n => (b n : ℤ)) =
        (PowerSeries.mk fun n => (a n : ℤ))

private theorem series_rejected : ¬ seriesArena.Law seriesRejected := by
  intro h
  have hbad := congrArg PowerSeries.constantCoeff h.1
  norm_num [seriesRejected, realize] at hbad
  have hactual := shell_formula 0
  norm_num at hactual
  omega

def seriesFamily : Registration seriesArena (type_of% (@result)) where
  actual := realize seriesSignature (fun _ _ n => a n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨result, seriesRejected, series_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    seriesArena.Law _ seriesRejected series_rejected
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change a 0 ≠ a 1
    norm_num [shell_formula]

def seriesAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization seriesSignature) Type Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination.seriesUnit
  realizationName := ``seriesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨seriesArena⟩
  objectArena := .source ⟨seriesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source seriesArena ⟨seriesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize seriesSignature (fun _ _ n => a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms distance_formula
#print axioms shell_formula
#print axioms result
#print axioms metricAudit
#print axioms shellAudit
#print axioms seriesAudit

end
end Reg.D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination
