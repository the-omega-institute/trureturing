import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SupportGap
import Reg.Support.DependentFamily

/-! Observe the set of active rows. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane Finset

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SupportGap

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
  Law M := ∀ {W Y : Type u} [DecidableEq W] [DecidableEq Y]
    (S : Finset W) (N : W → Finset Y) (n : ℕ),
    activeSupport S N → (M.readout () W S).card = n → supportBounds S N n

private abbrev X := ULift.{u} (Fin 7)

private theorem three_card : (three X.{u}).card = 3 := by
  have h : ∃ H : Family X.{u}, H.card = 3 :=
    ⟨{⟨0⟩,⟨1⟩,⟨2⟩},by decide⟩
  unfold three
  rw [dite_eq_left h]
  exact h.choose_spec

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let N : X.{u} → Finset X.{u} := fun _ => ∅
  have h : activeSupport ∅ N := by simp [activeSupport]
  have b := (law ∅ N 3 h three_card).1
  simp at b

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨X.{u}, ∅, three X.{u}, ?_⟩
  change (∅ : Family X.{u}) ≠ three X.{u}
  intro h
  have n : (three X.{u}).card = 3 := three_card
  rw [← h,card_empty] at n
  contradiction

def source_registration : Registration arena.{u} (type_of% (@support_gap.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@support_gap, rejected, rejected_law⟩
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
    (@support_gap.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SupportGap.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SupportGap.source_registration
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
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SupportGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body",
        "domain","fn","arg","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SupportGap
