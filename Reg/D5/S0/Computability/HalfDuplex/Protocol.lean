import D5.S0.Computability.HalfDuplex.Protocol
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The second budget alone is observed. Erasing it loses the one-bit projection. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S0.Computability.HalfDuplex.Protocol

open _root_.D5.S0.Computability.HalfDuplex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private def projection (x : Bool) (_ : Unit) : Bool := x

private theorem one_bit : ClassicalComputes projection 1 :=
  ⟨.alice id (fun b => .leaf b), Nat.le_refl 1, fun _ _ => rfl⟩

private theorem no_bit : ¬ HalfDuplexComputes projection 0 := by
  rintro ⟨P, correct⟩
  have h₀ : P.aliceOut [] = false := (correct false () (fun _ => (false,false))).1
  have h₁ : P.aliceOut [] = true := (correct true () (fun _ => (false,false))).1
  cases h₀.symm.trans h₁

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun (_ : Unit) => Nat) (fun (_ : Unit) => Nat)

private def actual : Realization signature :=
  realize signature
    (fun (_ : Unit) (_ : Unit) (rounds : Nat) => rounds)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun (_ : Unit) (_ : Unit) (_rounds : Nat) => 0)
    (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : Nat) ≠ 1
  decide

namespace Characterization

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {X Y Z : Type} (f : X → Y → Z) (h : ℕ),
      ClassicalComputes f h ↔ WithOneSender f (R.readout () () h)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hh : WithOneSender projection 0 := (law projection 1).mp one_bit
  obtain ⟨P, _, correct⟩ := hh
  exact no_bit ⟨P, correct⟩

/-- Identity observation recovers the exact source proposition definitionally. -/
def sourceRegistration :
    Registration arena (type_of% @classical_iff_one_sender) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classical_iff_one_sender, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@classical_iff_one_sender) (Realization signature) Unit Unit where
  unitName := .str ``classical_iff_one_sender "__information_unit"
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
  readout := some (realize signature
    (fun (_ : Unit) (_ : Unit) (rounds : Nat) => rounds)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.Protocol
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Characterization

namespace Simulation

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {X Y Z : Type} {f : X → Y → Z} {h : ℕ},
      ClassicalComputes f h → HalfDuplexComputes f (R.readout () () h)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  exact no_bit (law one_bit)

/-- Identity observation recovers the exact source proposition definitionally. -/
def sourceRegistration :
    Registration arena (type_of% @classical_translates_halfDuplex) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classical_translates_halfDuplex, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@classical_translates_halfDuplex) (Realization signature) Unit Unit where
  unitName := .str ``classical_translates_halfDuplex "__information_unit"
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
  readout := some (realize signature
    (fun (_ : Unit) (_ : Unit) (rounds : Nat) => rounds)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.Protocol
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Simulation

end Reg.D5.S0.Computability.HalfDuplex.Protocol
