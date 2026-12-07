import D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound registrations for the two weighted counting laws and the initial shells. -/

namespace Reg.D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination

open _root_.D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination
open _root_.D5.S3.StatisticalMechanics.KisrhombilleFaceCoordination (Simplex)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

local notation "classSize" =>
  _root_.D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination.multiplicity

noncomputable section

private abbrev Count := Simplex → ℕ → Fin 3 → ℕ

private abbrev WeightedParameters := Σ _ : ℕ, Simplex

private abbrev weightedSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature WeightedParameters (fun _ => Simplex) (fun _ => ℕ)

private def weightedActual (c : Count) : Realization weightedSignature :=
  realize weightedSignature (fun _ p s => c s p.1 (simplexClass p.2.1)) (fun e => nomatch e)

private def weightedRejected (c : Count) : Realization weightedSignature :=
  realize weightedSignature (fun _ p s => c s p.1 (simplexClass p.2.1) + 1)
    (fun e => nomatch e)

private def weightedArena (c : Count) : Arena where
  signature := weightedSignature
  Law R := ∀ (n : ℕ) (s t : Simplex),
    classSize (simplexClass s.1) * R.readout () ⟨n, t⟩ s =
      classSize (simplexClass t.1) * c t n (simplexClass s.1)

private def shellArena : Arena := weightedArena shell

private def ballArena : Arena := weightedArena ball

private theorem weighted_rejected (c : Count) :
    ¬ (weightedArena c).Law (weightedRejected c) := by
  intro h
  have hbad := h 0 (root 0) (root 0)
  change 1 * (c (root 0) 0 0 + 1) = 1 * c (root 0) 0 0 at hbad
  omega

private theorem weighted_dependence (c : Count)
    (h₀ : c (root 0) 0 0 = 1) (h₁ : c (root 1) 0 0 = 0) :
    ObservationalDependence weightedSignature (weightedActual c) := by
  intro _
  refine ⟨⟨0, root 0⟩, root 0, root 1, ?_⟩
  change c (root 0) 0 0 ≠ c (root 1) 0 0
  rw [h₀, h₁]
  decide

def shellFamily : Registration shellArena (type_of% (@weighted_shell)) where
  actual := weightedActual shell
  bridge := Iff.rfl
  variation := ⟨weighted_shell, weightedRejected shell, weighted_rejected shell⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ (weighted_rejected shell)
  dependence := weighted_dependence shell (initial_shells 0 0).1 (initial_shells 1 0).1

private theorem ball_zero (s : Simplex) (Y : Fin 3) : ball s 0 Y = shell s 0 Y := by
  simp only [ball, shell, Nat.le_zero]

def ballFamily : Registration ballArena (type_of% (@weighted_ball)) where
  actual := weightedActual ball
  bridge := Iff.rfl
  variation := ⟨weighted_ball, weightedRejected ball, weighted_rejected ball⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ (weighted_rejected ball)
  dependence := weighted_dependence ball
    ((ball_zero (root 0) 0).trans (initial_shells 0 0).1)
    ((ball_zero (root 1) 0).trans (initial_shells 1 0).1)

def shellAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@weighted_shell) (Realization weightedSignature) Type Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination.shellUnit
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
  readout := some (realize weightedSignature
    (fun _ p s => shell s p.1 (simplexClass p.2.1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def ballAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@weighted_ball) (Realization weightedSignature) Type Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination.ballUnit
  realizationName := ``ballFamily
  realizationSource := none
  generated := false
  arena := .source ⟨ballArena⟩
  objectArena := .source ⟨ballArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ballArena ⟨ballFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize weightedSignature
    (fun _ p s => ball s p.1 (simplexClass p.2.1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev initialSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Fin 3) (fun _ => Fin 3) (fun _ => ℕ)

private def initialActual : Realization initialSignature :=
  realize initialSignature (fun _ Y X => shell (root X) 0 Y) (fun e => nomatch e)

private def initialRejected : Realization initialSignature :=
  realize initialSignature (fun _ Y X => shell (root X) 0 Y + 1) (fun e => nomatch e)

private def initialArena : Arena where
  signature := initialSignature
  Law R := ∀ X Y : Fin 3,
    R.readout () Y X = (if X = Y then 1 else 0) ∧
      shell (root X) 1 Y = shellOneMatrix X Y

private theorem initial_rejected : ¬ initialArena.Law initialRejected := by
  intro h
  have hbad := (h 0 0).1
  change shell (root 0) 0 0 + 1 = 1 at hbad
  have hactual : shell (root 0) 0 0 = 1 := (initial_shells 0 0).1
  omega

def initialFamily : Registration initialArena (type_of% (@initial_shells)) where
  actual := initialActual
  bridge := Iff.rfl
  variation := ⟨initial_shells, initialRejected, initial_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ initial_rejected
  dependence := by
    intro _
    refine ⟨(0 : Fin 3), (0 : Fin 3), (1 : Fin 3), ?_⟩
    change shell (root 0) 0 0 ≠ shell (root 1) 0 0
    rw [(initial_shells 0 0).1, (initial_shells 1 0).1]
    decide

def initialAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@initial_shells) (Realization initialSignature) Type Unit where
  unitName := `Reg.D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination.initialUnit
  realizationName := ``initialFamily
  realizationSource := none
  generated := false
  arena := .source ⟨initialArena⟩
  objectArena := .source ⟨initialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source initialArena ⟨initialFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize initialSignature (fun _ Y X => shell (root X) 0 Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms weighted_shell
#print axioms weighted_ball
#print axioms initial_shells
#print axioms shellAudit
#print axioms ballAudit
#print axioms initialAudit

end
end Reg.D5.S3.StatisticalMechanics.KisrhombilleTypedCoordination
