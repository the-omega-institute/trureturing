import D5.S3.Combinatorics.LymRankThree.LowerBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Information escape registration for the uniform LYM lower bound. -/

namespace Reg.D5.S3.Combinatorics.LymRankThree.LowerBound

open _root_.D5.S3.Combinatorics.LymRankThree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u

private abbrev WeightParameters := Σ V : Type u, Fintype V

private abbrev weightSignature :=
  _root_.Reg.Support.UniverseSingleReadout.signature WeightParameters.{u}
    (fun p => Finset (Finset p.1)) (fun _ => ℝ)

private def uniformArena : Arena where
  signature := weightSignature.{u}
  Law R := ∀ {V : Type u} [DecidableEq V] [f : Fintype V] {F : Finset (Finset V)},
    RankThreeMaximal F → 3 ≤ Fintype.card V →
    (1 : ℝ) / 2 - 1 / Fintype.card V ≤ R.readout () ⟨V, f⟩ F

private def rejectedWeight : Realization weightSignature.{u} :=
  realize weightSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedWeight_fails : ¬ uniformArena.{u}.Law rejectedWeight := by
  intro h
  let V := ULift.{u} (Fin 3)
  have hcard : Fintype.card V = 3 := by simp [V]
  have hAtThree := h (V := V) singleton_empty_rankThreeMaximal (by simp [hcard])
  change (1 : ℝ) / 2 - 1 / Fintype.card V ≤ 0 at hAtThree
  rw [hcard] at hAtThree
  norm_num at hAtThree

private def uniformFamily :
    Registration uniformArena.{u} (type_of% @lymWeight_ge_half_sub_inv.{u}) where
  actual := realize weightSignature (fun _ p F => @lymWeight p.1 p.2 F) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@lymWeight_ge_half_sub_inv.{u}, rejectedWeight, rejectedWeight_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    uniformArena.{u}.Law _ rejectedWeight rejectedWeight_fails
  dependence := by
    intro _
    let V := ULift.{u} (Fin 3)
    refine ⟨⟨V, inferInstance⟩, (∅ : Finset (Finset V)), ({∅} : Finset (Finset V)), ?_⟩
    change lymWeight (∅ : Finset (Finset V)) ≠ lymWeight {∅}
    rw [lymWeight_singleton_empty]
    simp [lymWeight]

def uniformRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@lymWeight_ge_half_sub_inv.{u}) (Realization weightSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``lymWeight_ge_half_sub_inv "__information_unit"
  realizationName := ``uniformFamily
  realizationSource := none
  generated := false
  arena := .source ⟨uniformArena.{u}⟩
  objectArena := .source ⟨uniformArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source uniformArena.{u} ⟨uniformFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize weightSignature.{u}
    (fun _ p F => @lymWeight p.1 p.2 F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.LymRankThree.LowerBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.LymRankThree.LowerBound
