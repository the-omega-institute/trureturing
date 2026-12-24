import D5.S3.ObserverMemory.Prediction.IterateCoincidence
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.ObserverMemory.Prediction.IterateCoincidence

open _root_.D5.S3.ObserverMemory.Prediction.IterateCoincidence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev coincidenceArena : Arena where
  signature := signature
  Law R := ∀ {α : Type u} [Fintype α] (a b : ℕ),
    (∀ f : α → α, f^[a] = f^[b]) ↔
      R.readout () () a = b ∨ (Fintype.card α - 1 ≤ a ∧ Fintype.card α - 1 ≤ b ∧
        a ≡ b [MOD (Finset.Icc 1 (Fintype.card α)).lcm id])

private theorem coincidence_rejected : ¬ coincidenceArena.{u}.Law one := by
  intro h
  have h0 := (h (α := ULift.{u} (Fin 2)) 0 0).mp fun _ => rfl
  rw [Fintype.card_ulift, Fintype.card_fin] at h0
  rcases h0 with h1 | ⟨h1, _⟩
  · exact Nat.one_ne_zero h1
  · exact absurd h1 (by decide)

def coincidenceFamily : Registration coincidenceArena.{u} (type_of% @forall_iterate_eq_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@forall_iterate_eq_iff.{u},one,coincidence_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ coincidence_rejected
  dependence := depends

def coincidenceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@forall_iterate_eq_iff.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.ObserverMemory.Prediction.IterateCoincidence.forall_iterate_eq_iff.__information_unit
  realizationName := `Reg.D5.S3.ObserverMemory.Prediction.IterateCoincidence.coincidenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coincidenceArena.{u}⟩
  objectArena := .source ⟨coincidenceArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coincidenceArena.{u} ⟨coincidenceFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Prediction.IterateCoincidence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev countArena : Arena where
  signature := signature
  Law R := ∀ {α : Type u} [Fintype α],
    (Set.range fun (a : ℕ) (f : α → α) => f^[R.readout () () a]).ncard =
      Fintype.card α - 1 + (Finset.Icc 1 (Fintype.card α)).lcm id

private theorem count_rejected : ¬ countArena.{u}.Law one := by
  intro h
  have h0 := h (α := ULift.{u} (Fin 2))
  have hone : (Set.range fun (_ : ℕ) (f : ULift.{u} (Fin 2) → ULift.{u} (Fin 2)) => f^[1]).ncard
      = 1 := by
    rw [Set.range_const, Set.ncard_singleton]
  have h1 := hone.symm.trans h0
  rw [Fintype.card_ulift, Fintype.card_fin] at h1
  exact absurd h1 (by decide)

def countFamily : Registration countArena.{u} (type_of% @ncard_range_iterate.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ncard_range_iterate.{u},one,count_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ count_rejected
  dependence := depends

def countRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ncard_range_iterate.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.ObserverMemory.Prediction.IterateCoincidence.ncard_range_iterate.__information_unit
  realizationName := `Reg.D5.S3.ObserverMemory.Prediction.IterateCoincidence.countFamily
  realizationSource := none
  generated := false
  arena := .source ⟨countArena.{u}⟩
  objectArena := .source ⟨countArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena.{u} ⟨countFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Prediction.IterateCoincidence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.ObserverMemory.Prediction.IterateCoincidence
