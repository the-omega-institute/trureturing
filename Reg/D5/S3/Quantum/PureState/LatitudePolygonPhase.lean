import D5.S3.Quantum.PureState.LatitudePolygonPhase
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.PureState.LatitudePolygonPhase

open _root_.D5.S3.Quantum.PureState.LatitudePolygonPhase
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

private def constant (c : ℝ) : Realization signature :=
  realize signature (fun _ _ _ => c) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

private abbrev defectArena : Arena where
  signature := signature
  Law R := ∀ {t N : ℝ}, 2 ≤ N → ¬ (t = 1 / 2 ∧ N = 2) →
    2 * Real.pi * R.readout () () t - polygonPhase t N =
      N * (t * (1 - t) * (1 - 2 * t)) *
        ∫ u in (0 : ℝ)..(2 * Real.pi / N),
          (1 - Real.cos u) / (1 - 2 * t * (1 - t) * (1 - Real.cos u))

private theorem defect_rejected : ¬ defectArena.Law (constant 1) := by
  intro h
  have hbad : 2 * Real.pi * (1 : ℝ) - polygonPhase (1 / 2) 3 = _ :=
    @h (1 / 2) 3 (by norm_num) (by norm_num)
  have hgood := polygonPhase_defect (t := 1 / 2) (N := 3)
    (by norm_num) (by norm_num)
  have := hbad.trans hgood.symm
  linarith [Real.pi_pos]

private abbrev trichotomyArena : Arena where
  signature := signature
  Law R := ∀ {t : ℝ}, 0 < t → t < 1 →
    (t < 1 / 2 → StrictMonoOn (polygonPhase t) (Set.Ici 2)) ∧
    (t = 1 / 2 → ∀ N : ℝ, 2 < N → polygonPhase (R.readout () () t) N = Real.pi) ∧
    (1 / 2 < t → StrictAntiOn (polygonPhase t) (Set.Ici 2))

private theorem trichotomy_rejected : ¬ trichotomyArena.Law (constant 0) := by
  intro h
  have hbad : polygonPhase 0 3 = Real.pi :=
    (@h (1 / 2) (by norm_num) (by norm_num)).2.1 rfl 3 (by norm_num)
  have hzero : polygonPhase 0 3 = 0 := by simp [polygonPhase, stepPhase]
  exact Real.pi_ne_zero (hbad.symm.trans hzero)

def defectFamily : Registration defectArena (type_of% @polygonPhase_defect) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@polygonPhase_defect,constant 1,defect_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ defect_rejected
  dependence := depends

def defectRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@polygonPhase_defect) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.LatitudePolygonPhase.polygonPhase_defect.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.LatitudePolygonPhase.defectFamily
  realizationSource := none
  generated := false
  arena := .source ⟨defectArena⟩
  objectArena := .source ⟨defectArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source defectArena ⟨defectFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.LatitudePolygonPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def trichotomyFamily : Registration trichotomyArena (type_of% @polygonPhase_trichotomy) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@polygonPhase_trichotomy,constant 0,trichotomy_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ trichotomy_rejected
  dependence := depends

def trichotomyRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@polygonPhase_trichotomy) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.LatitudePolygonPhase.polygonPhase_trichotomy.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.LatitudePolygonPhase.trichotomyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨trichotomyArena⟩
  objectArena := .source ⟨trichotomyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source trichotomyArena ⟨trichotomyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.LatitudePolygonPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.LatitudePolygonPhase
