import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Entanglement.PrimeBipartiteReplica

open _root_.D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Classical

universe u v

/-- Observe the source norm at its complex amplitude operand. -/
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- All source binders, including the finite dictionaries, remain in the Law. -/
def arena : Arena where
  signature := signature
  Law r := ∀ {L : Type u} {R : Type v} [Fintype L] [Fintype R]
    {p : ℕ} [NeZero p] (A : Matrix L R (ZMod p)),
      ∑ x : L ⊕ R → ZMod p, (r.readout () () (graphState A x)) ^ 2 = 1

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  have ht := h (L := ULift.{u} Unit) (R := ULift.{v} Unit) (p := 2) 0
  change (∑ _ : ULift.{u} Unit ⊕ ULift.{v} Unit → ZMod 2, (0 : ℝ) ^ 2) = 1 at ht
  simp at ht

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
  norm_num

def normalization_family : Registration arena.{u,v}
    (type_of% @graphState_normalized.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@graphState_normalized.{u,v}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def normalization_registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@graphState_normalized.{u,v}) (Realization signature) Type Unit := {
  unitName := `Reg.D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.normalization_unit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.PrimeBipartiteReplica.normalization_family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨normalization_family.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
