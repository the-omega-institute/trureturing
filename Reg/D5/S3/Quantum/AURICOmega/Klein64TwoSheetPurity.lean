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
  Law R := ∀ (r : ℚ) (M : State), M.IsSymm → M.trace = 1 → ∀ (k : ℕ),
    let N := R.readout () ⟨r,k⟩ M
    (N * N).trace = 1/8 + ((mass M - 1/2)^2 + r^(2*(k+1))*(coherence M)^2)/2

/-- Uniform on both sheets, or uniform on the first sheet only. -/
private def initial (both : Bool) : State := fun i j =>
  if i = j then (if both then 1/8 else if i.1 then 0 else 1/4) else 0

private theorem initial_symm (b : Bool) : (initial b).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst j
    rfl
  · simp [Matrix.transpose_apply, initial, h, Ne.symm h]

private theorem initial_trace (b : Bool) : (initial b).trace = 1 := by
  cases b <;> decide +kernel

private theorem orbit_purity (b : Bool) :
    let N := (step 0)^[0+1] (initial b)
    (N * N).trace = (if b then 1/8 else 1/4 : ℚ) := by
  have h := two_sheet_purity 0 (initial b) (initial_symm b) (initial_trace b) 0
  exact h.trans (by cases b <;> decide +kernel)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h 0 (initial true) (initial_symm true) (initial_trace true) 0
  change ((0 : State) * 0).trace = _ at bad
  exact (by decide +kernel : ¬ ((0 : State) * 0).trace =
    1/8 + ((mass (initial true) - 1/2)^2 + (0:ℚ)^(2*(0+1))*(coherence (initial true))^2)/2) bad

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
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"], stateBinder := 0, functionOperand := false,
      stateOperand := some #["arg"], booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Orbit

end Reg.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
