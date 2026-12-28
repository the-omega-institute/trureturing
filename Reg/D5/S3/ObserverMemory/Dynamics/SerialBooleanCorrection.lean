import D5.S3.ObserverMemory.Dynamics.SerialBooleanCorrection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.ObserverMemory.Dynamics.SerialBooleanCorrection

open _root_.D5.S3.ObserverMemory.Dynamics.SerialBooleanCorrection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u

private abbrev bitSig := signature Unit (fun _ => Bool) (fun _ => Bool)
private abbrev natSig := signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def bitActual := realize bitSig (fun _ _ b => !b) (fun q => nomatch q)
private def natActual := realize natSig (fun _ _ n => Nat.succ n) (fun q => nomatch q)

private theorem bitDependence : ObservationalDependence bitSig bitActual := by
  intro _
  exact ⟨(), false, true, Bool.noConfusion⟩

private theorem natDependence : ObservationalDependence natSig natActual := by
  intro _
  exact ⟨(), 0, 1, Nat.succ_ne_succ_iff.mpr Nat.zero_ne_one⟩

namespace FixedSubset

private def rejected := realize bitSig (fun _ _ _ => true) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := bitSig
  Law R :=
    ∀ {I : Type u} [DecidableEq I] (target : I → Bool) (first second h₀ g₀ : Bool)
      (queries : List I) (_ : ∃ a b, target a ≠ target b),
      ∃ i, (fixedRun target first second ⟨fun _ => h₀, fun _ => g₀⟩ queries).predict i =
        R.readout () () (target i)

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro law
  let target : ULift.{u} Bool → Bool := ULift.down
  obtain ⟨i, hi⟩ := law target false false false false [] ⟨⟨false⟩, ⟨true⟩, Bool.false_ne_true⟩
  exact Bool.false_ne_true hi

def source : Registration arena.{u} (type_of% @fixed_subset_fails.{u}) where
  actual := realize bitSig (fun _ _ b => !b) (fun q => nomatch q)
  bridge := Iff.rfl
  variation := ⟨@fixed_subset_fails.{u}, rejected, bad⟩
  sensitivity := sensitivity arena.Law bitActual rejected bad
  dependence := bitDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fixed_subset_fails.{u}) (Realization bitSig) Unit Unit where
  unitName := .str ``fixed_subset_fails "audit"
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
  readout := some (realize bitSig (fun _ _ b => !b) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.SerialBooleanCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedSubset

namespace EditBound

private def rejected := realize natSig (fun _ _ _ => 0) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := natSig
  Law R :=
    ∀ {I : Type u} [DecidableEq I] [Fintype I] (target : I → Bool) (query : ℕ → I)
      (init : Tables I) (t : ℕ),
      edits target query init t + potential target (run target query init t) = potential target init ∧
        edits target query init t ≤ R.readout () () (Fintype.card I)

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro law
  let target : ULift.{u} Unit → Bool := fun _ => true
  let query : ℕ → ULift.{u} Unit := fun _ => ⟨()⟩
  let init : Tables (ULift.{u} Unit) := ⟨fun _ => false, fun _ => false⟩
  have h := (law target query init 1).2
  change 1 ≤ 0 at h
  omega

def source : Registration arena.{u} (type_of% @edit_bound.{u}) where
  actual := realize natSig (fun _ _ n => Nat.succ n) (fun q => nomatch q)
  bridge := Iff.rfl
  variation := ⟨@edit_bound.{u}, rejected, bad⟩
  sensitivity := sensitivity arena.Law natActual rejected bad
  dependence := natDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@edit_bound.{u}) (Realization natSig) Unit Unit where
  unitName := .str ``edit_bound "audit"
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
  readout := some (realize natSig (fun _ _ n => Nat.succ n) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.SerialBooleanCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EditBound

namespace Learning

private def rejected := realize bitSig (fun _ _ _ => true) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := bitSig
  Law R :=
    ∀ {I : Type u} [DecidableEq I] [Fintype I] (target : I → Bool) (query : ℕ → I)
      (init : Tables I),
      (∃ N, (∀ n ≥ N, run target query init n = run target query init N) ∧
        ∀ i, (run target query init N).predict i = target i) ↔
      ∀ i N, (∀ n ≥ N, (run target query init n).predict i = R.readout () () (target i)) →
        ∃ n ≥ N, query n = i

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro law
  let target : ULift.{u} Bool → Bool := fun _ => true
  let query : ℕ → ULift.{u} Bool := fun _ => ⟨false⟩
  let init : Tables (ULift.{u} Bool) := ⟨fun _ => true, fun _ => true⟩
  have hs (n : ℕ) : run target query init n = init := by
    induction n with
    | zero => rfl
    | succ n ih => simp [run, ih, init, target, Tables.predict, Tables.correct]
  obtain ⟨n, _, h⟩ := (law target query init).mp
    ⟨0, fun n _ => (hs n).trans (hs 0).symm, fun _ => rfl⟩
    ⟨true⟩ 0 (fun n _ => by rw [hs]; rfl)
  exact Bool.false_ne_true (congrArg ULift.down h)

def source : Registration arena.{u} (type_of% @learns_iff.{u}) where
  actual := realize bitSig (fun _ _ b => !b) (fun q => nomatch q)
  bridge := Iff.rfl
  variation := ⟨@learns_iff.{u}, rejected, bad⟩
  sensitivity := sensitivity arena.Law bitActual rejected bad
  dependence := bitDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@learns_iff.{u}) (Realization bitSig) Unit Unit where
  unitName := .str ``learns_iff "audit"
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
  readout := some (realize bitSig (fun _ _ b => !b) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.SerialBooleanCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body", "domain", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Learning

namespace Attainment

private def rejected := realize natSig (fun _ _ n => n + 2) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := natSig
  Law R :=
    ∀ {I : Type u} [DecidableEq I] [Fintype I] [Nonempty I],
      ∃ (target : I → Bool) (query : ℕ → I) (init : Tables I),
        let N := R.readout () () (Fintype.card I)
        edits target query init N = N ∧
        (∀ i, (run target query init N).predict i = target i) ∧
        ∀ t < N, ∃ i, (run target query init t).predict i ≠ target i

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨target, query, init, h, _⟩ := law (I := ULift.{u} Unit)
  change edits target query init (Fintype.card (ULift.{u} Unit) + 2) =
    Fintype.card (ULift.{u} Unit) + 2 at h
  have hb := (edit_bound target query init (Fintype.card (ULift.{u} Unit) + 2)).2
  omega

def source : Registration arena.{u} (type_of% @edit_bound_attained.{u}) where
  actual := realize natSig (fun _ _ n => Nat.succ n) (fun q => nomatch q)
  bridge := Iff.rfl
  variation := ⟨@edit_bound_attained.{u}, rejected, bad⟩
  sensitivity := sensitivity arena.Law natActual rejected bad
  dependence := natDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@edit_bound_attained.{u}) (Realization natSig) Unit Unit where
  unitName := .str ``edit_bound_attained "audit"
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
  readout := some (realize natSig (fun _ _ n => Nat.succ n) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.SerialBooleanCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "value", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Attainment

end
end Reg.D5.S3.ObserverMemory.Dynamics.SerialBooleanCorrection
