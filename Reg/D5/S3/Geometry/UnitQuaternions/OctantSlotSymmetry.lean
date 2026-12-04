import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry

namespace Reg.D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
universe u v

open _root_.D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

private def bitSquare : Digit ≃ (Bool × Bool) where
  toFun
    | none => (false, false)
    | some i => if i = 0 then (true, true) else if i = 1 then (false, true) else (true, false)
  invFun
    | (false, false) => none
    | (true, true) => some 0
    | (false, true) => some 1
    | (true, false) => some 2
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def onePosition : (PUnit.{u + 1} → Digit) ≃ (ULift.{v} Bool × ULift.{v} Bool) :=
  (Equiv.funUnique _ _).trans (bitSquare.trans (Equiv.prodCongr Equiv.ulift.symm Equiv.ulift.symm))

namespace Parity

private abbrev signature := SingleDependentReadout.signature Unit (fun _ => (Equiv.Perm (Fin 3))) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ _ => reverses) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ => fun _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (I : Type u) (g : Equiv.Perm (Fin 3)) (w : I → Digit × Digit),
    evenEncoder I (fun i => Prod.map (Option.map g) (Option.map g) (w i)) =
      actSlot (fun v i => Option.map g (v i)) (r.readout () () g) (evenEncoder I w)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let g := Equiv.swap (1 : Fin 3) 2
  let w : PUnit.{u + 1} → Digit × Digit := fun _ => (none, some 0)
  have same := congrArg (fun p => p.1 PUnit.unit) (h _ g w)
  exact (by decide : (some (1 : Fin 3)) ≠ some 2) same

def family : Registration arena.{u} (type_of% (@evenEncoder_natural)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨evenEncoder_natural, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 1, Equiv.swap (1 : Fin 3) 2, ?_⟩
    decide +kernel

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evenEncoder_natural) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry.evenEncoder_natural.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry.Parity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => reverses) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Parity

namespace Rotation

private abbrev signature := SingleDependentReadout.signature Unit (fun _ => Digit) (fun _ => Digit)

private def actual : Realization signature :=
  realize signature (fun _ _ => rotate) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ => id) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (I : Type u) (Y : Type v) [Fintype Y] (s : Function.End Y) (e : (I → Digit) ≃ (Y × Y)),
    (∀ w, e (fun i => r.readout () () (w i)) = Prod.map s s (e w)) →
      Fintype.card Y ≡ 1 [MOD 3]

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  have impossible := h PUnit (ULift Bool) (fun x => x) onePosition (fun _ => rfl)
  exact (by decide : ¬ (2 ≡ 1 [MOD 3])) (by simpa using impossible)

def family : Registration arena.{u,v} (type_of% (@card_objects_mod_three)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨card_objects_mod_three, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), none, some 0, ?_⟩
    decide +kernel

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_objects_mod_three) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry.card_objects_mod_three.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry.Rotation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => rotate) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rotation

namespace Transpose

private abbrev signature := SingleDependentReadout.signature Unit (fun _ => Digit) (fun _ => Digit)

private def actual : Realization signature :=
  realize signature (fun _ _ => rotate) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ => id) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (I : Type u) (Y : Type v) [Nonempty I] (e : (I → Digit) ≃ (Y × Y))
      (s : Y → Y) (b : Bool), (∀ w, e (fun i => reflect (w i)) = (e w).swap) →
      ¬ ∀ w, e (fun i => r.readout () () (w i)) = actSlot s b (e w)

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  have mirror (w : PUnit.{u + 1} → Digit) :
      onePosition.{u,v} (fun i => reflect (w i)) = (onePosition w).swap := by
    have finite : ∀ d, bitSquare (reflect d) = (bitSquare d).swap := by decide +kernel
    exact congrArg (Prod.map ULift.up ULift.up) (finite (w PUnit.unit))
  exact h PUnit (ULift Bool) onePosition id false mirror (fun _ => rfl)

def family : Registration arena.{u,v} (type_of% (@literal_transpose_obstruction)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨literal_transpose_obstruction, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), none, some 0, ?_⟩
    decide +kernel

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@literal_transpose_obstruction) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry.literal_transpose_obstruction.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry.Transpose.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => rotate) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Transpose

end

end Reg.D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry
