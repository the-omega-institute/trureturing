import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Decoherence.ExactQubitBathErasure

/-! Source-bound audit for multiplication through the retained marginal. -/

set_option autoImplicit false
noncomputable section

universe u v

open Matrix LeanInformationAudit
open scoped Kronecker
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceRight)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.ExactQubitBathErasure (record_trace_mul_embed)

namespace Reg.D5.S3.Quantum.Decoherence.ExactQubitBathErasure

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun n => Matrix n n ℂ)
    (fun n => Matrix n n ℂ → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    (C : Matrix A A ℂ) (ρ : Matrix (A × B) (A × B) ℂ),
    L.readout () A (partialTraceRight (ρ * (C ⊗ₖ (1 : Matrix B B ℂ)))) (partialTraceRight ρ * C)

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  exact h (A := ULift.{u} Unit) (B := ULift.{v} Unit) 0 0

def sourceRegistration : Registration arena.{u,v} (type_of% @record_trace_mul_embed.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@record_trace_mul_embed.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, (fun _ _ => 1), ?_⟩
    intro h
    have he := Eq.mp (congrFun h 0) (Eq.refl 0)
    have hc := congrFun (congrFun he ⟨()⟩) ⟨()⟩
    exact one_ne_zero (show (1 : ℂ) = 0 from hc)

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@record_trace_mul_embed.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `ExactQubitBathErasure.record_trace_mul_embed.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.ExactQubitBathErasure.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.ExactQubitBathErasure
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Decoherence.ExactQubitBathErasure
