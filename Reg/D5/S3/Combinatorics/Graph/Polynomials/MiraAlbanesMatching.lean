import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.Polynomials.MiraAlbanesMatching

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Polynomials.MatchingLabelLimit
open LeanInformationAudit
open scoped BigOperators Classical

namespace Reg.D5.S3.Combinatorics.Graph.Polynomials.MiraAlbanesMatching

open _root_.D5.S3.Combinatorics.Graph.Polynomials.MiraAlbanesMatching (result)

universe u

noncomputable section

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ x => x.im) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law r := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (x : ℂ),
    (∑ e : V ≃ Fin (Fintype.card V), (paperMatrix G x e).det) /
      (Fintype.card V).factorial = 0 → r.readout () () x = 0

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hzero : (∑ e : PUnit.{u+1} ≃ Fin (Fintype.card PUnit.{u+1}),
      (paperMatrix (⊥ : SimpleGraph PUnit.{u+1}) 0 e).det) /
      (Fintype.card PUnit.{u+1}).factorial = 0 := by
    have hz (e : PUnit.{u+1} ≃ Fin (Fintype.card PUnit.{u+1})) :
        paperMatrix (⊥ : SimpleGraph PUnit.{u+1}) 0 e = 0 := by
      ext i j
      simp [paperMatrix]
    have hcard : Fintype.card PUnit.{u+1} = 1 := by simp
    let : Nonempty (Fin (Fintype.card PUnit.{u+1})) := ⟨⟨0, by omega⟩⟩
    have hsum : (∑ e : PUnit.{u+1} ≃ Fin (Fintype.card PUnit.{u+1}),
        (paperMatrix (⊥ : SimpleGraph PUnit.{u+1}) 0 e).det) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      rw [hz e, Matrix.det_zero]
    rw [hsum, zero_div]
  have hh := h (⊥ : SimpleGraph PUnit.{u+1}) 0 hzero
  exact one_ne_zero hh

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, Complex.I, ?_⟩
  change (0 : ℂ).im ≠ Complex.I.im
  simp

def family : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Polynomials.MiraAlbanesMatching.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.MiraAlbanesMatching.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x.im) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.MiraAlbanesMatching
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Polynomials.MiraAlbanesMatching
