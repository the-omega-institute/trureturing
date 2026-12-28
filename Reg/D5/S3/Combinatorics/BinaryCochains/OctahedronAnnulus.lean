import D5.S3.Combinatorics.BinaryCochains.OctahedronAnnulus
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the edge labelling in the statements on the annulus. Each rejected realization
replaces one occurrence of the labelling by zero. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Combinatorics.BinaryCochains.OctahedronAnnulus

open _root_.D5.S3.Combinatorics.BinaryCochains.OctahedronAnnulus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.BinaryCochain (Antipodal BandFaces ClosedOff Edge Potential bandCurl crossing
  d0 d1 parity2 weight)

noncomputable section

/-- The crossing labelling of the face with all three bits one. -/
private def cross : Edge Bool Bool Bool := crossing true true true

private def still : Potential Bool Bool Bool :=
  ⟨fun _ => false, fun _ => false, fun _ => false⟩

private theorem same_none (f : Edge Bool Bool Bool) : Edge.Same (f.add (d0 still)) f :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The crossing labelling has zero curl off its two faces and an odd sum around the circle. -/
private theorem cross_class : Omega.And (ClosedOff true true true cross)
    (Omega.Eq (parity2 cross.ab) Omega.Bool.true) :=
  (crossing_class_iff_odd_circle true true true cross).1 ⟨still, same_none cross⟩

private abbrev sig : Signature :=
  signature Unit (fun _ => Edge Bool Bool Bool) (fun _ => Edge Bool Bool Bool)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- The edge labelling is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => .zero) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), .zero, ⟨fun _ _ => true, fun _ _ => false, fun _ _ => false⟩, fun h =>
    Bool.noConfusion (congrArg (fun f : Edge Bool Bool Bool => f.ab true true) h)⟩

namespace GradientIffEvenCircle

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (x y z : Omega.Bool) (f : Edge Omega.Bool Omega.Bool Omega.Bool),
      Omega.Iff
        (Omega.Exists fun g : Potential Omega.Bool Omega.Bool Omega.Bool =>
          Edge.Same (R.readout () () f) (d0 g))
        (Omega.And (ClosedOff x y z f) (Omega.Eq (parity2 f.ab) Omega.Bool.false))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  Bool.noConfusion (cross_class.2.symm.trans
    ((h true true true cross).1 ⟨still, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩).2)

def source : Registration arena (type_of% @gradient_iff_even_circle) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gradient_iff_even_circle, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gradient_iff_even_circle) (Realization sig) Unit Unit where
  unitName := .str ``gradient_iff_even_circle "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.BinaryCochains.OctahedronAnnulus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GradientIffEvenCircle

namespace CrossingClassIffOddCircle

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (x y z : Omega.Bool) (f : Edge Omega.Bool Omega.Bool Omega.Bool),
      Omega.Iff
        (Omega.Exists fun g : Potential Omega.Bool Omega.Bool Omega.Bool =>
          Edge.Same (f.add (d0 g)) (crossing x y z))
        (Omega.And (ClosedOff x y z f)
          (Omega.Eq (parity2 (R.readout () () f).ab) Omega.Bool.true))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  Bool.noConfusion (show false = true from
    ((h true true true cross).1 ⟨still, same_none cross⟩).2)

def source : Registration arena (type_of% @crossing_class_iff_odd_circle) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@crossing_class_iff_odd_circle, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@crossing_class_iff_odd_circle) (Realization sig) Unit Unit where
  unitName := .str ``crossing_class_iff_odd_circle "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.BinaryCochains.OctahedronAnnulus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CrossingClassIffOddCircle

namespace OddCircleNeedsThreeEdges

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (x y z : Omega.Bool) (f : Edge Omega.Bool Omega.Bool Omega.Bool)
      (_ : ClosedOff x y z f) (_ : Omega.Eq (parity2 f.ab) Omega.Bool.true)
      (g : Potential Omega.Bool Omega.Bool Omega.Bool),
      Omega.Nat.le Omega.Nat.zero.succ.succ.succ (weight ((R.readout () () f).add (d0 g)))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show 3 ≤ 0 from h true true true cross cross_class.1 cross_class.2 still) (by decide)

def source : Registration arena (type_of% @odd_circle_needs_three_edges) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@odd_circle_needs_three_edges, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@odd_circle_needs_three_edges) (Realization sig) Unit Unit where
  unitName := .str ``odd_circle_needs_three_edges "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.BinaryCochains.OctahedronAnnulus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn",
        "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OddCircleNeedsThreeEdges

namespace NoContraction

private abbrev arena : Arena where
  signature := sig
  Law R := Omega.Not (Omega.Exists fun h₁ : Edge Omega.Bool Omega.Bool Omega.Bool →
          Potential Omega.Bool Omega.Bool Omega.Bool =>
      Omega.Exists fun h₂ : BandFaces → Edge Omega.Bool Omega.Bool Omega.Bool =>
        ∀ e, Edge.Same ((d0 (h₁ e)).add (h₂ (bandCurl e))) (R.readout () () e))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  h ⟨fun _ => still, fun _ => .zero, fun _ =>
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

def source : Registration arena (type_of% @no_contraction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@no_contraction, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_contraction) (Realization sig) Unit Unit where
  unitName := .str ``no_contraction "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.BinaryCochains.OctahedronAnnulus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NoContraction

end

end Reg.D5.S3.Combinatorics.BinaryCochains.OctahedronAnnulus
