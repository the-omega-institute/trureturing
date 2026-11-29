import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.FiniteOrderContrast
import Mathlib.Algebra.Module.ULift

/-! The rational coefficient in the unit branch of the full finite-order classification. -/

namespace Reg.D5.S3.Quantum.AURICOmega.FiniteOrderContrast

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.FiniteOrderContrast (abs_rational_coefficient_of_endomorphisms)
open LeanInformationAudit Module

set_option autoImplicit false

noncomputable section

universe u

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => |d|) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ d => |d| + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [AddCommGroup E] [Module ℂ E]
      {U V : End ℂ E} {m n : ℕ} {d : ℚ},
    m ≠ 0 → n ≠ 0 →
    U ^ m = 1 → V ^ n = 1 → U ≠ 1 →
    (∀ x, V (U x) - (d : ℂ) • U x = V x - (d : ℂ) • V (V x)) →
    R.readout () () d = 1 ∨ |d| = 1 / 2 ∨ |d| = 2

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let E := ULift.{u} ℂ
  have hU : (-1 : End ℂ E) ≠ 1 := by
    intro he
    have hv := congrArg (fun f : End ℂ E => (f (ULift.up 1)).down) he
    simp only [LinearMap.neg_apply, End.one_apply] at hv
    change -(1 : ℂ) = 1 at hv
    norm_num at hv
  have hfalse := h (E := E) (U := -1) (V := 1) (m := 2) (n := 1) (d := 1)
    (by decide) (by decide) (by simp) (by simp) hU (by intro x; simp)
  change |(1 : ℚ)| + 1 = 1 ∨ |(1 : ℚ)| = 1 / 2 ∨ |(1 : ℚ)| = 2 at hfalse
  norm_num at hfalse

def family :
    Registration arena.{u} (type_of% @abs_rational_coefficient_of_endomorphisms.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@abs_rational_coefficient_of_endomorphisms.{u}, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := fun _ => ⟨(), 0, 1, by change |(0 : ℚ)| ≠ |(1 : ℚ)|; norm_num⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@abs_rational_coefficient_of_endomorphisms.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.FiniteOrderContrast.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.FiniteOrderContrast.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => |d|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.FiniteOrderContrast
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.FiniteOrderContrast
