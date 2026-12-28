import D5.S3.Observer.Separation.BooleanBlockTeacher
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Observer.Separation.BooleanBlockTeacher

open _root_.D5.S3.Observer.Separation.BooleanBlockTeacher
open _root_.D5.S3.Observer.Separation.BooleanBlockRowRadius
open _root_.D5.S3.Observer.Separation.FixedBlockBoolean (Realized)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v w

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def rejected := realize sig (fun _ _ _ => 0) (fun q => nomatch q)

namespace Alphabet

private def actual := realize sig (fun _ _ n => Nat.succ n) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {I : Type u} {J : Type v} {X : I → Type w}
    [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)] [Nonempty J]
    (_ : ∀ i, 2 ≤ Fintype.card (X i)) (k : ℕ),
    (HintFeasible (X := X) (fun _ : J → Bool => ()) k ↔ Fintype.card I + Fintype.card J ≤ k) ∧
    (HintFeasible (X := X) (id : (J → Bool) → J → Bool) k ↔ R.readout () () (Fintype.card I) ≤ k)

private theorem bad : ¬ arena.{u,v,w}.Law rejected := by
  intro H
  let X : ULift.{u} Unit → Type w := fun _ => ULift.{w} Bool
  have h (i : ULift.{u} Unit) : 2 ≤ Fintype.card (X i) := by simp [X]
  have h0 := (H (J := ULift.{v} Unit) (X := X) h 0).2.mpr (show (0 : ℕ) ≤ 0 from le_rfl)
  have hh := (hint_thresholds (J := ULift.{v} Unit) h 0).2.mp h0
  omega

def source : Registration arena.{u,v,w} (type_of% @hint_thresholds.{u,v,w}) where
  actual := realize sig (fun _ _ n => Nat.succ n) (fun q => nomatch q)
  bridge := Iff.rfl
  variation := ⟨@hint_thresholds.{u,v,w}, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := fun _ => ⟨(), 0, 1, Nat.succ_ne_succ_iff.mpr Nat.zero_ne_one⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@hint_thresholds.{u,v,w}) (Realization sig) Unit Unit where
  unitName := .str ``hint_thresholds "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => Nat.succ n) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockTeacher
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Alphabet

namespace Distance

private def actual := realize sig (fun _ _ n => n) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {I : Type u} {J : Type v} {X : I → Type w}
    [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]
    (s : Tables I X J) (f : Realized X (J → Bool)),
    ∃ t : Tables I X J, t.predict = f.val ∧
      (∀ (state : ℕ → Tables I X J) (n : ℕ), state 0 = s → (state n).predict = f.val →
        rowDistance s t ≤ pathCost state (R.readout () () n)) ∧
      ∀ (schedule : ℕ → ∀ i, X i),
        (∀ x N, (∀ n ≥ N, (run t s schedule n).predict x ≠ f.val x) →
          ∃ n ≥ N, schedule n = x) →
        ∃ n, (run t s schedule n).predict = f.val ∧ pathCost (run t s schedule) n = rowDistance s t

private theorem bad : ¬ arena.{u,v,w}.Law rejected := by
  intro H
  let X : ULift.{u} Unit → Type w := fun _ => ULift.{w} Bool
  have hsize (i : ULift.{u} Unit) : 2 ≤ Fintype.card (X i) := by simp [X]
  obtain ⟨s, f, hf⟩ := (sharp_radius (J := ULift.{v} Unit) hsize 0).2
  obtain ⟨t, ht, hd, _⟩ := H s f
  let state (n : ℕ) := if n = 0 then s else t
  have h := hd state 1 (by simp [state]) (by simpa [state] using ht)
  change rowDistance s t ≤ pathCost state 0 at h
  have hb := hf t ht
  have hp : 0 < Nat.pred (rowBound X (ULift.{v} Unit)) := by simp [rowBound, X]
  have h0 : pathCost state 0 = 0 := by simp [pathCost]
  omega

def source : Registration arena.{u,v,w} (type_of% @shortest_correction.{u,v,w}) where
  actual := realize sig (fun _ _ n => n) (fun q => nomatch q)
  bridge := Iff.rfl
  variation := ⟨@shortest_correction.{u,v,w}, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@shortest_correction.{u,v,w}) (Realization sig) Unit Unit where
  unitName := .str ``shortest_correction "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => n) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockTeacher
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Distance

end

end Reg.D5.S3.Observer.Separation.BooleanBlockTeacher
