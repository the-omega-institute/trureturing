import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.CosetActions.AtesC9Kernel
import Reg.Support.UniverseSingleReadout

/-! Observe the image of a group element in the cube presentation and the
output function at a coset state in the family classification. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.FiniteGroups.CosetActions.AtesC9Kernel

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.CosetActions.AtesC9Kernel
  (M₃ Parameters ates71b_c9 iota output problem71b_family_iff red)

noncomputable section

private theorem zmodNine_one_ne_zero : (1 : ZMod 9) ≠ 0 := by
  letI : DecidableEq (ZMod 9) := ZMod.decidableEq 9
  decide

namespace Kernel

private abbrev Params := Σ _ : Bool, Σ _ : Fin 3, Fin 3

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params (fun _ => Multiplicative (ZMod 9))
    (fun p => M₃ p.1 p.2.1 p.2.2)

def actual : Realization signature :=
  realize signature (fun _ p g => iota p.1 p.2.1 p.2.2 g) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (invert : Bool) (u v : Fin 3) (g : Multiplicative (ZMod 9)),
    r.readout () ⟨invert, ⟨u, v⟩⟩ g = 1 ↔ if invert then red g.toAdd = 0 else g.toAdd = 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero : (1 : ZMod 9) = 0 :=
    (h false 0 0 (Multiplicative.ofAdd (1 : ZMod 9))).mp rfl
  exact zmodNine_one_ne_zero hzero

def sourceRegistration : Registration arena (type_of% (@ates71b_c9)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ates71b_c9, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro _
    refine ⟨⟨false, ⟨0, 0⟩⟩, 1, Multiplicative.ofAdd (1 : ZMod 9), ?_⟩
    change iota false 0 0 1 ≠ iota false 0 0 (Multiplicative.ofAdd (1 : ZMod 9))
    rw [map_one]
    intro h
    have hzero : (1 : ZMod 9) = 0 := (ates71b_c9 false 0 0 _).mp h.symm
    exact zmodNine_one_ne_zero hzero

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@ates71b_c9) (Realization signature) Unit Unit where
  unitName := `D5.S3.FiniteGroups.CosetActions.AtesC9Kernel.ates71b_c9.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.CosetActions.AtesC9Kernel.Kernel.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.CosetActions.AtesC9Kernel
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Kernel

namespace Family

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (ZMod 3 → ZMod 9 → ZMod 9)
    (fun _ => ZMod 3) (fun _ => ZMod 9 → ZMod 9)

def actual : Realization signature :=
  realize signature (fun _ θ i => θ i) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

open Function in
abbrev arena : Arena where
  signature := signature
  Law r := ∀ θ : ZMod 3 → ZMod 9 → ZMod 9,
    ((∀ i, Function.Bijective (r.readout () θ i)) ∧
      (∀ i g t, θ i (g + t) = θ i g + θ (i + red g) t) ∧
      (∃ g, red (θ 0 g) ≠ red g) ∧
      (∃ i, (θ i)^[3] ≠ id)) ↔
      ∃! p : Parameters, θ = output p.1 p.2.1 p.2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Exact kernel reduction of all eighteen finite representatives requires the higher limit.
private theorem representative_unique :
    ∃! p : Parameters, output false 0 0 = output p.1 p.2.1 p.2.2 := by
  let samples (θ : ZMod 3 → ZMod 9 → ZMod 9) := (θ 0 3, θ 0 1, θ 0 2)
  have unique : ∀ p : Parameters,
      samples (output false 0 0) = samples (output p.1 p.2.1 p.2.2) → p = (false, 0, 0) := by
    dsimp only [samples]
    decide
  refine ⟨(false, 0, 0), rfl, ?_⟩
  intro p hp
  exact unique p (congrArg samples hp)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbij : Function.Bijective (fun _ : ZMod 9 => (0 : ZMod 9)) :=
    ((h (output false 0 0)).mpr representative_unique).1 0
  apply zmodNine_one_ne_zero.symm
  exact hbij.1 rfl

def sourceRegistration : Registration arena (type_of% (@problem71b_family_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨problem71b_family_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro _
    refine ⟨output false 0 0, 0, 1, ?_⟩
    change output false 0 0 0 ≠ output false 0 0 1
    intro h
    have hAtOne := congrFun h (1 : ZMod 9)
    have hzero : output false 0 0 0 1 = 2 := by decide
    have hone : output false 0 0 1 1 = 8 := by decide
    rw [hzero, hone] at hAtOne
    exact (by decide : (2 : ZMod 9) ≠ 8) hAtOne

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@problem71b_family_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.FiniteGroups.CosetActions.AtesC9Kernel.problem71b_family_iff.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.CosetActions.AtesC9Kernel.Family.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.CosetActions.AtesC9Kernel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Family

end

end Reg.D5.S3.FiniteGroups.CosetActions.AtesC9Kernel
