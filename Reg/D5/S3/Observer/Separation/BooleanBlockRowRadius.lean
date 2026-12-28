import D5.S3.Observer.Separation.BooleanBlockRowRadius
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Observer.Separation.BooleanBlockRowRadius

open _root_.D5.S3.Observer.Separation.BooleanBlockRowRadius
open _root_.D5.S3.Observer.Separation.FixedBlockBoolean (Realized)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v w

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual := realize sig (fun _ _ n => Nat.pred n) (fun q => nomatch q)
private def rejected := realize sig (fun _ _ _ => 0) (fun q => nomatch q)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} {J : Type v} {X : I → Type w}
    [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)] [Nonempty I] [Nonempty J]
    (_ : ∀ i, 2 ≤ Fintype.card (X i)),
    (∀ (s : Tables I X J) (f : Realized X (J → Bool)),
      ∃ t : Tables I X J, t.predict = f.val ∧ rowDistance s t ≤ R.readout () () (rowBound X J)) ∧
    ∃ (s : Tables I X J) (f : Realized X (J → Bool)),
      ∀ t : Tables I X J, t.predict = f.val → Nat.pred (rowBound X J) ≤ rowDistance s t

private theorem bad : ¬ arena.{u,v,w}.Law rejected := by
  intro H
  let X : ULift.{u} Unit → Type w := fun _ => ULift.{w} Bool
  have hsize (i : ULift.{u} Unit) : 2 ≤ Fintype.card (X i) := by simp [X]
  obtain ⟨s, f, hf⟩ := (sharp_radius (J := ULift.{v} Unit) hsize).2
  obtain ⟨t, ht, hdist⟩ := (H (J := ULift.{v} Unit) (X := X) hsize).1 s f
  have h := hf t ht
  change rowDistance s t ≤ 0 at hdist
  have hpos : 0 < Nat.pred (rowBound X (ULift.{v} Unit)) := by simp [rowBound, X]
  omega

def source : Registration arena.{u,v,w} (type_of% @sharp_radius.{u,v,w}) where
  actual := realize sig (fun _ _ n => Nat.pred n) (fun q => nomatch q)
  bridge := Iff.rfl
  variation := ⟨@sharp_radius.{u,v,w}, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 2, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_radius.{u,v,w}) (Realization sig) Unit Unit where
  unitName := .str ``sharp_radius "audit"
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
  readout := some (realize sig (fun _ _ n => Nat.pred n) (fun q => nomatch q))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockRowRadius
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body",
        "fn","arg","body","body","arg","body","arg","arg","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Observer.Separation.BooleanBlockRowRadius
