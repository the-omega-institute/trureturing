import D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall
open Finset

universe u

private abbrev Parameters := Type u × ℕ

private abbrev signature : Signature where
  Params := Parameters.{u}
  State p := (Axis × p.1) → (Axis × p.1) → ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Axis → Axis → p.1 → p.1 → ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p X => physicalChannelAtDepth p.2 X) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ _ _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature.{u}
  Law r := ∀ {R : Type u} (n : ℕ) (X : (Axis × R) → (Axis × R) → ℂ)
    (i j : Axis) (a b : R),
    r.readout () (R,n) X i j a b = if i = j then (∑ k : Axis, X (k,a) (k,b))/4 else 0

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hc := h (R := PUnit.{u+1}) 0 (fun _ _ => 1) 0 0 PUnit.unit PUnit.unit
  norm_num [erased, realize] at hc

def source : Registration arena.{u} (type_of% @physical_positive_depth_one_call.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_positive_depth_one_call.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j h
      change Unit at i j
      exact False.elim (h (Subsingleton.elim j i))
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨(PUnit.{u+1}, 0), (fun _ _ => 0), (fun _ _ => 1), ?_⟩
    intro h
    have hs := congrFun (congrFun (congrFun (congrFun h 0) 0) PUnit.unit) PUnit.unit
    change physicalChannelAtDepth 0 (fun (_ _ : Axis × PUnit.{u+1}) => 0) 0 0 PUnit.unit PUnit.unit =
      physicalChannelAtDepth 0 (fun (_ _ : Axis × PUnit.{u+1}) => 1) 0 0 PUnit.unit PUnit.unit at hs
    rw [physical_positive_depth_one_call, physical_positive_depth_one_call] at hs
    norm_num at hs

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@physical_positive_depth_one_call.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall.physical_positive_depth_one_call.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p X => physicalChannelAtDepth p.2 X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","fn","fn","fn","fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall
