import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Dynamics.OrbitClosure.CountableCocycleRefutation

/-!
# The original continuous-cocycle evaluation family

The complete transfer telescope is retained. The readout is the actual
continuous function c(g), evaluated on the original space X. The source
operand selection and escape-origin identity remain unspecified.
-/

namespace Reg.D5.S1.Dynamics.OrbitClosure.CountableCocycleRefutation

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S1.Dynamics.OrbitClosure.CountableCocycleRefutation

noncomputable section

universe u v

structure Inputs where
  G : Type u
  X : Type v
  topology : TopologicalSpace X
  c : letI := topology; G → C(X, ℝ)
  g : G

def signature : Signature where
  Params := Inputs.{u,v}
  State P := P.X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v} :=
  realize signature (fun _ P => P.c P.g) (fun e => nomatch e)

def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {G : Type u} [group : Group G] {X : Type v} [topology : TopologicalSpace X]
    (α : G →* (X ≃ₜ X)) (_hsq : ∀ g : G, g * g = 1) (h : G)
    (_hcover : ∀ g x, α g x = x ∨ α g x = α h x)
    (c : G → C(X, ℝ)) (_hc : c ∈ Z1 α), ∀ g x,
      R.readout () ⟨G, X, topology, c, g⟩ x =
        delta α ((-(1 / 2 : ℝ)) • c h) g x

private theorem actual_law : arena.{u,v}.Law actual := @two_point_transfer.{u,v}

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  have he := @h (ULift.{u} PUnit) inferInstance (ULift.{v} PUnit) inferInstance
    (1 : ULift.{u} PUnit →* (ULift.{v} PUnit ≃ₜ ULift.{v} PUnit))
    (fun _ => Subsingleton.elim _ _) 1
    (fun _ _ => Or.inl (Subsingleton.elim _ _))
    (fun _ => 0) (by intros; simp) 1 (ULift.up PUnit.unit)
  norm_num [rejected, realize, delta] at he

def transferFamily : Registration arena.{u,v} (type_of% (@two_point_transfer.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_law, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let P : Inputs.{u,v} := ⟨ULift.{u} PUnit, ULift.{v} ℝ, inferInstance,
      fun _ => ⟨ULift.down, continuous_uliftDown⟩, ULift.up PUnit.unit⟩
    refine ⟨P, ULift.up 0, ULift.up 1, ?_⟩
    norm_num [actual, realize, P]

def registration_transfer : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@two_point_transfer.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S1.Dynamics.OrbitClosure.CountableCocycleRefutation.transferUnit
  realizationName := `Reg.D5.S1.Dynamics.OrbitClosure.CountableCocycleRefutation.transferFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨transferFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v} (fun _ P => P.c P.g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Dynamics.OrbitClosure.CountableCocycleRefutation
