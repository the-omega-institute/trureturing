import D5.S0.Automata.SingleMarkerDepth
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Automata.SingleMarkerDepth

open _root_.D5.S0.Automata.PeriodicReport
open _root_.D5.S0.Automata.SingleMarkerDepth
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

namespace ConstantDepth

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Y : Type} {q p : ℕ} {A : ℕ → Y} {blank : Y}
    (_hs : Single q p A blank) (_hq : 2 ≤ q) (d : ℕ) (b : Bool) (N : ℕ),
    (AdaptiveCost (List.replicate d b) A blank (R.readout () () N) ↔
      max 1 d + q - 2 ≤ N) ∧
    (FixedCost (List.replicate d b) A blank N ↔ max 1 d + q - 2 ≤ N)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have he := (h marker (by decide) 2 false 2).1.mpr (by decide)
  have hl := (constant_depth marker (by decide) 2 false 0).1.mp he
  exact (by decide : ¬ max 1 2 + 2 - 2 ≤ (0 : ℕ)) hl

def sourceRegistration :
    Registration arena (type_of% @constant_depth) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@constant_depth, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@constant_depth) (Realization signature) Unit Unit where
  unitName := .str ``constant_depth "__information_unit"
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
    owner := `D5.S0.Automata.SingleMarkerDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ConstantDepth

namespace NeedleDepth

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Y : Type} {q p : ℕ} {A : ℕ → Y} {blank : Y}
    (_hs : Single q p A blank) (_hq : 2 ≤ q) {a b : Bool} (_hab : a ≠ b)
    (n : ℕ) (_hn : 0 < n) (N : ℕ),
    (AdaptiveCost (needle a b n) A blank (R.readout () () N) ↔
      q * (n + 1) - 1 + (q - 2) / orbit q (n + 1) ≤ N) ∧
    (FixedCost (needle a b n) A blank N ↔
      q * (n + 1) - 1 + (q - 2) / orbit q (n + 1) ≤ N)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hab : true ≠ false := by decide
  have he := (h marker (by decide) hab 1 (by decide) 3).1.mpr (by decide)
  have hl := (needle_depth marker (by decide) hab 1 (by decide) 0).1.mp he
  exact (by decide : ¬ 2 * (1 + 1) - 1 + (2 - 2) / orbit 2 (1 + 1) ≤ 0) hl

def sourceRegistration :
    Registration arena (type_of% @needle_depth) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@needle_depth, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@needle_depth) (Realization signature) Unit Unit where
  unitName := .str ``needle_depth "__information_unit"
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
    owner := `D5.S0.Automata.SingleMarkerDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NeedleDepth
end Reg.D5.S0.Automata.SingleMarkerDepth
