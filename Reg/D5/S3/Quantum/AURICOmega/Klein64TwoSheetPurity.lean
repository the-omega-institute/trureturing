import D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Register the gate average and the state reached on the two-sheet orbit. -/
namespace Reg.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity

open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module

set_option autoImplicit false

namespace Twirl

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Mat) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ _ => gateMean) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ X : Mat, R.readout () () X = (X.trace / 4) • (1 : Mat)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := congrArg (fun M : Mat => M 0 0) (h 1)
  change (0 : Mat) 0 0 = _ at bad
  norm_num at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change gateMean 0 ≠ gateMean 1
  rw [uniform_gate_twirl, uniform_gate_twirl]
  intro h
  have bad := congrArg (fun M : Mat => M 0 0) h
  norm_num at bad

def source : Registration arena (type_of% @uniform_gate_twirl) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨uniform_gate_twirl, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@uniform_gate_twirl) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.uniform_gate_twirl.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.Twirl.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => gateMean) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"], stateBinder := 0, functionOperand := false,
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Twirl

namespace Orbit

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℚ, ℕ) (fun _ => State) (fun _ => State)

private def actual : Realization signature :=
  realize signature (fun _ p M => (step p.1)^[p.2+1] M) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r : ℚ) (M : State) (k : ℕ),
    let N := R.readout () ⟨r,k⟩ M
    (N * N).trace = ((sheetTrace M false false)^2 + (sheetTrace M true true)^2 +
      2*r^(2*(k+1))*sheetTrace M false true*sheetTrace M true false)/4

/-- Uniform on both sheets, or uniform on the first sheet only. -/
private def initial (both : Bool) : State := fun i j =>
  if i = j then (if both then 1/8 else if i.1 then 0 else 1/4) else 0

private theorem orbit_purity (b : Bool) :
    let N := (step 0)^[0+1] (initial b)
    (N * N).trace = (if b then 1/8 else 1/4 : ℚ) := by
  have h := two_sheet_purity 0 (initial b) 0
  exact h.trans (by cases b <;> decide +kernel)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h 0 (initial true) 0
  change ((0 : State) * 0).trace = _ at bad
  exact (by decide +kernel : ¬ ((0 : State) * 0).trace =
    ((sheetTrace (initial true) false false)^2 + (sheetTrace (initial true) true true)^2 +
      2*(0:ℚ)^(2*(0+1))*sheetTrace (initial true) false true*sheetTrace (initial true) true false)/4) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨0,0⟩, initial true, initial false, ?_⟩
  change (step 0)^[0+1] (initial true) ≠ (step 0)^[0+1] (initial false)
  intro h
  have bad := congrArg (fun N : State => (N * N).trace) h
  exact (by norm_num : (1/8 : ℚ) ≠ 1/4) ((orbit_purity true).symm.trans (bad.trans (orbit_purity false)))

def source : Registration arena (type_of% @two_sheet_purity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨two_sheet_purity, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@two_sheet_purity) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.two_sheet_purity.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.Orbit.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p M => (step p.1)^[p.2+1] M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "value"], stateBinder := 0, functionOperand := false,
      stateOperand := some #["arg"], booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Orbit

namespace Reachability

private abbrev arena : Arena where
  signature := Orbit.signature
  Law R := ∀ (r : ℚ) (k : ℕ) (N : State),
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ R.readout () ⟨r,k⟩ M = N) ↔
      ∃ X Z : ℚ, N = output X Z ∧
        (if r = 0 then X = 0 ∧ Z^2 ≤ 1 else (X / r^(k+1))^2 + Z^2 ≤ 1)

private theorem erased_fails : ¬ arena.Law Orbit.erased := by
  intro h
  obtain ⟨_, _, _, he⟩ := (h 0 0 (output 0 0)).mpr ⟨0, 0, rfl, by norm_num⟩
  change (0 : State) = output 0 0 at he
  have entry := congrArg (fun M : State => M (false, 0) (false, 0)) he
  exact (by decide +kernel : (0 : State) (false, 0) (false, 0) ≠
    output 0 0 (false, 0) (false, 0)) entry

def source : Registration arena (type_of% @two_sheet_reachability) where
  actual := Orbit.actual
  bridge := Iff.rfl
  variation := ⟨two_sheet_reachability, Orbit.erased, erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law Orbit.actual Orbit.erased erased_fails
  dependence := Orbit.dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@two_sheet_reachability) (Realization Orbit.signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.two_sheet_reachability.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.Reachability.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Orbit.signature (fun _ p M => (step p.1)^[p.2+1] M)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg", "arg", "fn", "arg"],
      stateBinder := 3, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reachability

namespace Lift

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℚ (fun _ => ℚ) (fun _ => State)

private def actual : Realization signature :=
  realize signature (fun _ x z => sheetLift x z) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (x z : ℚ), x^2 + z^2 ≤ 1 →
    (R.readout () x z).PosSemidef ∧ (R.readout () x z).trace = 1 ∧
      sheetTrace (R.readout () x z) = sheet x z

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have ht := (h 0 0 (by norm_num)).2.1
  change (0 : State).trace = 1 at ht
  simp at ht

def source : Registration arena (type_of% @sheetLift_correct) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sheetLift_correct, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro role
    refine ⟨0, 0, 1, ?_⟩
    change sheetLift 0 0 ≠ sheetLift 0 1
    intro h
    have bad := congrArg (fun M : State => M (false,0) (false,0)) h
    norm_num [sheetLift, sheet, Matrix.submatrix] at bad

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sheetLift_correct) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.sheetLift_correct.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.Lift.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ x z => sheetLift x z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"], stateBinder := 1, functionOperand := false,
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lift

namespace Coordinates

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => State) (fun _ => Matrix Bool Bool ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ => sheetTrace) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {M : State}, M.PosSemidef → M.trace = 1 →
    ∃ x z : ℚ, R.readout () () M = sheet x z

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨hp, ht, _⟩ := sheetLift_correct 0 0 (by norm_num)
  obtain ⟨x,z,he⟩ := h hp ht
  change (0 : Matrix Bool Bool ℚ) = sheet x z at he
  have hf := congrArg (fun A : Matrix Bool Bool ℚ => A false false) he
  have ht := congrArg (fun A : Matrix Bool Bool ℚ => A true true) he
  simp [sheet] at hf ht
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), sheetLift 0 0, sheetLift 0 1, ?_⟩
  change sheetTrace (sheetLift 0 0) ≠ sheetTrace (sheetLift 0 1)
  rw [(sheetLift_correct 0 0 (by norm_num)).2.2, (sheetLift_correct 0 1 (by norm_num)).2.2]
  intro h
  exact (by decide +kernel : sheet 0 0 false false ≠ sheet 0 1 false false)
    (congrArg (fun A : Matrix Bool Bool ℚ => A false false) h)

def source : Registration arena (type_of% @coordinates) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coordinates, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@coordinates) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.coordinates.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.Coordinates.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => sheetTrace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "fn", "arg"], stateBinder := 0, functionOperand := false,
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coordinates

private theorem zero_ne_center : (0 : State) ≠ output 0 0 := by
  intro h
  exact (by decide +kernel : (0 : State) (false,0) (false,0) ≠ output 0 0 (false,0) (false,0))
    (congrArg (fun M : State => M (false,0) (false,0)) h)

namespace PositiveIterate

private abbrev arena : Arena where
  signature := Orbit.signature
  Law R := ∀ {M : State} {x z : ℚ}, sheetTrace M = sheet x z → ∀ (r : ℚ) (k : ℕ),
    R.readout () ⟨r,k⟩ M = output (r^(k+1)*x) ((-1:ℚ)^(k+1)*z)

private theorem erased_fails : ¬ arena.Law Orbit.erased := by
  intro h
  have hs := (sheetLift_correct 0 0 (by norm_num)).2.2
  have he := h hs 0 0
  apply zero_ne_center
  change (0 : State) = output ((0 : ℚ)^(0+1)*0) ((-1 : ℚ)^(0+1)*0) at he
  simpa using he

def source : Registration arena (type_of% @positive_iterate) where
  actual := Orbit.actual
  bridge := Iff.rfl
  variation := ⟨@positive_iterate, Orbit.erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law Orbit.actual Orbit.erased erased_fails
  dependence := Orbit.dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@positive_iterate) (Realization Orbit.signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.positive_iterate.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.PositiveIterate.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Orbit.signature (fun _ p M => (step p.1)^[p.2+1] M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
    definition := none
    coordinates := #[4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"], stateBinder := 0, functionOperand := false,
      stateOperand := some #["arg"], booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PositiveIterate

namespace ImageDisk

private abbrev arena : Arena where
  signature := Orbit.signature
  Law R := ∀ {N : State} (r : ℚ) (k : ℕ),
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ R.readout () ⟨r,k⟩ M = N) ↔
      ∃ x z : ℚ, x^2+z^2 ≤ 1 ∧ N = output (r^(k+1)*x) ((-1:ℚ)^(k+1)*z)

private theorem erased_fails : ¬ arena.Law Orbit.erased := by
  intro h
  obtain ⟨M, _, _, he⟩ := (h (N := output 0 0) 0 0).mpr ⟨0, 0, by norm_num, by simp⟩
  exact zero_ne_center he

def source : Registration arena (type_of% @image_disk) where
  actual := Orbit.actual
  bridge := Iff.rfl
  variation := ⟨@image_disk, Orbit.erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law Orbit.actual Orbit.erased erased_fails
  dependence := Orbit.dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@image_disk) (Realization Orbit.signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.image_disk.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.ImageDisk.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Orbit.signature (fun _ p M => (step p.1)^[p.2+1] M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg", "arg", "fn", "arg"], stateBinder := 3, functionOperand := false,
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ImageDisk

namespace InjectOutput

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ × ℚ) (fun _ => State)

private def actual : Realization signature :=
  realize signature (fun _ _ p => output p.1 p.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := Function.Injective (R.readout () ())

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have eq : ((0, 0) : ℚ × ℚ) = (1, 0) := h rfl
  exact (by decide : ((0, 0) : ℚ × ℚ) ≠ (1, 0)) eq

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), (0, 0), (1, 0), ?_⟩
  exact fun h => (by decide : ((0, 0) : ℚ × ℚ) ≠ (1, 0)) (inject_output h)

def source : Registration arena (type_of% @inject_output) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨inject_output, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@inject_output) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.inject_output.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity.InjectOutput.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => output p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body"], stateBinder := 0, functionOperand := false,
      stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InjectOutput

end Reg.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
