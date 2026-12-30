import D5.S0.Automata.ReporterSeparation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Automata.ReporterSeparation

open _root_.D5.S0.Automata.PeriodicReport
open _root_.D5.S0.Automata.SingleMarkerDepth
open _root_.D5.S0.Automata.ReporterSeparation
open _root_.D5.S0.Automata.ReporterHitSchedule
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ N => N) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private theorem marker : Single 2 1 (fun i => i % 2) 0 := by
  constructor
  · intro i
    exact Nat.add_mod_right i 2
  · intro i
    change i % 2 ≠ 0 ↔ i % 2 = 1 % 2
    omega

namespace Separation

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Y : Type} {q p : ℕ} {A : ℕ → Y} {blank : Y}
    (_hs : Single q p A blank) (_hq : 2 ≤ q),
    StateDelay (List.replicate q false) A blank
      (2 * R.readout () () q - 1) (2 * q - 2) ∧
    StateDelay (needle true false (q - 1)) A blank
      (2 * q - 1) (2 * q - 2) ∧
    DepthLeast (List.replicate q false) A blank (2 * q - 2) ∧
    DepthLeast (needle true false (q - 1)) A blank (q * q + q - 3) ∧
    2 * q - 2 < q * q + q - 3

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have he := (h marker (by decide)).1.1
  have hl := (separation marker (by decide)).1.1
  have hbad : (3 : ℕ) ≤ 0 := hl.2 he.1
  exact (by decide : ¬ (3 : ℕ) ≤ 0) hbad

def sourceRegistration :
    Registration arena (type_of% @separation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@separation, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@separation) (Realization signature) Unit Unit where
  unitName := .str ``separation "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.ReporterSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg",
        "fn", "arg",
        "fn", "arg",
        "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Separation

end Reg.D5.S0.Automata.ReporterSeparation
