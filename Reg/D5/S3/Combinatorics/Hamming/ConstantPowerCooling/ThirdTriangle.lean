import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ThirdTriangle
import Reg.Support.DependentFamily

/-! Observe the vertex set of the first triangle. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane Finset

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ThirdTriangle

universe u

noncomputable section

abbrev Family (W : Type u) := Finset W

abbrev signature : Signature.{u + 1, u, 0, u, 0} where
  Params := Type u
  State := Family
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := Family
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ F => F) (fun e => nomatch e)

private def three (W : Type u) : Family W := by
  classical
  exact if h : ∃ H : Family W, H.card = 3 then h.choose else ∅

def rejected : Realization signature.{u} :=
  realize signature (fun _ W _ => three W) (fun e => nomatch e)

def arena : Arena.{u + 1, u, 0, u, 0} where
  signature := signature
  Law M := ∀ {W : Type u} [DecidableEq W] (V R G : Finset W) (r g b : W → Finset W),
    factorData V R G r g b → (M.readout () W R).card = 3 → blueShape V R G b

private abbrev X := ULift.{u} (Fin 7)

private theorem three_card : (three X.{u}).card = 3 := by
  have h : ∃ H : Family X.{u}, H.card = 3 :=
    ⟨{⟨0⟩,⟨1⟩,⟨2⟩},by decide⟩
  unfold three
  rw [dite_eq_left h]
  exact h.choose_spec

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let V : Finset X.{u} := {⟨0⟩,⟨1⟩,⟨2⟩,⟨3⟩,⟨4⟩,⟨5⟩,⟨6⟩}
  let G : Finset X.{u} := {⟨0⟩,⟨1⟩,⟨2⟩}
  let A : Finset X.{u} := {⟨0⟩,⟨3⟩,⟨4⟩}
  let C : Finset X.{u} := {⟨5⟩,⟨6⟩}
  let g := fun x : X.{u} => if x ∈ G then G.erase x else
    if x ∈ C then A.erase ⟨0⟩ else C
  let b := fun x : X.{u} => if x ∈ A then A.erase x else
    if x ∈ C then G.erase ⟨0⟩ else C
  let r := fun x => V \ (g x ∪ b x)
  have data : factorData V ∅ G r g b := by
    unfold factorData
    unfold r g b V G A C
    simp only [disjoint_iff_inter_eq_empty, Finset.forall_mem_insert,
      Finset.mem_singleton, forall_eq, Finset.notMem_empty, false_implies, forall_const]
    repeat' first | apply And.intro | decide +kernel
  have h := (law V ∅ G r g b data three_card).1
  simp at h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨X.{u}, ∅, three X.{u}, ?_⟩
  change (∅ : Family X.{u}) ≠ three X.{u}
  intro h
  have n : (three X.{u}).card = 3 := three_card
  rw [← h,card_empty] at n
  contradiction

def source_registration : Registration arena.{u} (type_of% (@third_triangle.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@third_triangle, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (@Subsingleton.elim Unit _ j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@third_triangle.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ThirdTriangle.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ThirdTriangle.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ThirdTriangle
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body",
        "domain","fn","arg","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ThirdTriangle
