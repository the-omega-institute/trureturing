import D5.S3.ConceptDynamics.Coding.DecisionTrees.PeriodicSuffixDecoding
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source audit for the window length on the threshold side. -/

set_option autoImplicit false

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.PeriodicSuffixDecoding

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.PeriodicSuffixDecoding
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u
noncomputable section

private abbrev sig := _root_.Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ k => k) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {A : Type u} (z : ℕ → A) (p r t k : ℕ) (cycle : Fin p → A)
    (hp : 0 < p), Function.Injective cycle → p + 2 ≤ r → r ≤ t → t ≤ 2 * r - p →
    (∀ a, 0 < a → a ≤ r → z a = phase cycle hp a) →
    (r < t → z (r + 1) ≠ phase cycle hp (r + 1)) →
    ((∃ decode : List A → Option A, ∀ i, 2 ≤ i → i ≤ t →
      decode (window z k i) = next z t i) ↔ r - p + 1 ≤ R.readout () () k)

private theorem rejected_not_law : ¬ arena.{u}.Law rejected := by
  intro h
  let z : ℕ → ULift.{u} Unit := fun _ => ⟨()⟩
  let cycle : Fin 1 → ULift.{u} Unit := fun _ => ⟨()⟩
  have injective : Function.Injective cycle := fun _ _ _ => Subsingleton.elim _ _
  have hprefix (a : ℕ) (_ : 0 < a) (_ : a ≤ 3) : z a = phase cycle (by decide) a := rfl
  have deviate (hbad : (3 : ℕ) < 3) : z 4 ≠ phase cycle (by decide) 4 :=
    (Nat.lt_irrefl _ hbad).elim
  have ok := (exact_window z 1 3 3 3 cycle (by decide) injective (by decide) (by decide)
    (by decide) hprefix deviate).mpr (by decide)
  have bad := (h z 1 3 3 3 cycle (by decide) injective (by decide) (by decide) (by decide)
    hprefix deviate).mp ok
  change (3 : ℕ) ≤ 0 at bad
  omega

def source : Registration arena.{u} (type_of% @exact_window.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_window.{u}, rejected, rejected_not_law.{u}⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_not_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exact_window.{u}) (Realization sig) Unit Unit where
  unitName := .str ``exact_window "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.PeriodicSuffixDecoding
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body",
        "body","body","body","body","body","body","body","arg","arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.PeriodicSuffixDecoding
