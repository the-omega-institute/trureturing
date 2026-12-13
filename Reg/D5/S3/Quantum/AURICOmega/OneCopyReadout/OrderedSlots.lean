import D5.S3.Quantum.AURICOmega.OneCopyReadout.OrderedSlots
import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.OneCopyReadout.OrderedSlots

open _root_.D5.S3.Quantum.AURICOmega.OneCopyReadout.OrderedSlots (probe_probabilities)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open private probe from D5.S3.Quantum.AURICOmega.OneCopyReadout.OrderedSlots

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

private structure Coordinate where
  index : Type u
  finite : Fintype index
  discrete : DecidableEq index
  row : index
  column : index

private abbrev signature : Signature.{u+1,u,0,0,0} where
  Params := Coordinate.{u}
  State c := Finset c.index
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def readProbe (c : Coordinate.{u}) (S : Finset c.index) : ℝ := by
  letI : Fintype c.index := c.finite
  letI : DecidableEq c.index := c.discrete
  exact Complex.normSq (probe S c.row c.column) /
    (∑ a, ∑ b, Complex.normSq (probe S a b))

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ c S => readProbe c S) (fun e => nomatch e)

private def zeroReadout : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena.{u+1,u,0,0,0} where
  signature := signature
  Law r := ∀ {I : Type u} [f : Fintype I] [d : DecidableEq I]
    (S : Finset I), S.Nonempty → ∀ i j : I,
    r.readout () ⟨I,f,d,i,j⟩ S = if i ∈ S ∧ j ∈ S then (S.card : ℝ)⁻¹ ^ 2 else 0

private theorem rejects_zero : ¬ arena.{u}.Law zeroReadout := by
  intro h
  let i : ULift.{u} Bool := ⟨true⟩
  have impossible := h ({i} : Finset (ULift.{u} Bool)) (by simp) i i
  norm_num [zeroReadout, realize] at impossible

private theorem varies (i j : ULift.{u} Bool) (ne : i ≠ j) :
    readProbe ⟨ULift.{u} Bool,inferInstance,inferInstance,i,i⟩ {i} ≠
      readProbe ⟨ULift.{u} Bool,inferInstance,inferInstance,i,i⟩ {j} := by
  unfold readProbe
  rw [probe_probabilities _ (by simp), probe_probabilities _ (by simp)]
  norm_num [ne]

noncomputable def source : Registration arena.{u} (type_of% @probe_probabilities.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@probe_probabilities, zeroReadout, rejects_zero⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout, ?_, ?_, rejects_zero⟩
      · intro j ne
        exact (ne (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    let i : ULift.{u} Bool := ⟨true⟩
    let j : ULift.{u} Bool := ⟨false⟩
    exact ⟨⟨ULift.{u} Bool,inferInstance,inferInstance,i,i⟩, {i}, {j},
      varies i j (by simp [i,j])⟩

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@probe_probabilities.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.OneCopyReadout.OrderedSlots.probe_probabilities.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.OneCopyReadout.OrderedSlots.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c S => readProbe c S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.OneCopyReadout.OrderedSlots
    definition := none
    coordinates := #[0, 1, 2, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.OneCopyReadout.OrderedSlots
