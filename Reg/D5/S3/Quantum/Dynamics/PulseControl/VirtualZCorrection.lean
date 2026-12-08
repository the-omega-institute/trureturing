import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Dynamics.PulseControl.VirtualZCorrection

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Dynamics.PulseControl.VirtualZCorrection

open LeanInformationAudit Quaternion
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.Dynamics.TwoPulseOrder
open _root_.D5.S3.Quantum.Dynamics.PulseControl.VirtualZCorrection

abbrev signature : DependentFamily.Signature where
  Params := Σ _u : ℍ[ℝ], ℝ
  State _ := ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ p B => axialComm (pulse p.1 p.2) B)
    (fun a => nomatch a)

def shifted : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 1 / 2) (fun a => nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ {u v : ℍ[ℝ]} (_ : normSq u.im = 1) (_ : normSq v.im = 1)
    (_ : u.imK = 0) (_ : v.imK = 0) (α β : ℝ),
    let A := pulse u α
    let B := pulse v β
    let P := B * A
    let Q := A * B
    let z := R.readout () ⟨u, α⟩ B
    IsWorst P Q (16 * z ^ 2 * (1 - z ^ 2)) ∧
    (∀ s : Slot, let C := slotRelative s A B
      let m := slotMinimum s A B
      C.re = 1 - 2 * z ^ 2 ∧ C.imK = 2 * z * slotScalar s A B ∧
      IsAxial (bestPhase C) ∧ IsWorst P (word s A B (bestPhase C)) m ∧
      ∀ Z : ℍ[ℝ], IsAxial Z →
        let R := word s A B Z
        let D := star P * R
        IsWorst P R (4 * (1 - overlap C Z ^ 2)) ∧
        (∀ x : ℍ[ℝ], IsUnitPure x →
          blochChord P R x = 4 * (1 - D.re ^ 2 - axisDot D x ^ 2) ∧
          (blochChord P R x = 4 * (1 - overlap C Z ^ 2) ↔ axisDot D x = 0)) ∧
        (∀ d : ℝ, IsWorst P R d → m ≤ d) ∧
        (IsWorst P R m ↔
          C.re ^ 2 + C.imK ^ 2 = 0 ∨ Z = bestPhase C ∨ Z = -bestPhase C)) ∧
    slotMinimum .output A B = slotMinimum .input A B ∧
    (z ≠ 0 →
      (slotMinimum .middle A B < slotMinimum .output A B ↔ 0 < A.re * B.re * axisDot A B) ∧
      (slotMinimum .middle A B = slotMinimum .output A B ↔ A.re * B.re * axisDot A B = 0)) ∧
    (Exact P Q ↔ z ^ 2 = 0 ∨ z ^ 2 = 1) ∧
    (∀ s : Slot, (∃ Z : ℍ[ℝ], IsAxial Z ∧ Exact P (word s A B Z)) ↔
      z = 0 ∨ (Real.cos (α / 2) = 0 ∧ Real.cos (β / 2) = 0)) ∧
    IsAxial (endPhase A B) ∧ endPhase A B * Q * endPhase A B = P

private theorem shiftedFails : ¬ arena.Law shifted := by
  intro h
  let u : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  have hu : normSq u.im = 1 := by norm_num [u, normSq_def']
  obtain ⟨x, _, hx⟩ := (h hu hu (by rfl) (by rfl) 0 0).1.2
  change blochChord (pulse u 0 * pulse u 0) (pulse u 0 * pulse u 0) x =
    16 * (1 / 2 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ) ^ 2) at hx
  norm_num [blochChord] at hx

abbrev sourceScope := type_of% (@virtualZ_correction)

/-- Vary the signed commutator coordinate at a fixed first pulse. -/
def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@virtualZ_correction, shifted, shiftedFails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨shifted, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, shiftedFails⟩
    · intro a
      exact nomatch a
  dependence := by
    intro i
    let u : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let v : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    refine ⟨⟨u, Real.pi⟩, u, v, ?_⟩
    change axialComm (pulse u Real.pi) u ≠ axialComm (pulse u Real.pi) v
    norm_num [u, v, axialComm, pulse]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@virtualZ_correction) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.VirtualZCorrection.virtualZ_correction.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.VirtualZCorrection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ p B => axialComm (pulse p.1 p.2) B) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.VirtualZCorrection
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Dynamics.PulseControl.VirtualZCorrection
