import D5.S3.Combinatorics.BinaryCochains.OctahedronRepair
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the edge labelling and of a vertex in the statements on repairs of the
octahedron. Each rejected realization replaces one occurrence by a constant. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Combinatorics.BinaryCochains.OctahedronRepair

open _root_.D5.S3.Combinatorics.BinaryCochains.OctahedronRepair
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.BinaryCochain (Antipodal Edge Potential crossing d0 d1 defects weight)
open Omega.BooleanColoringParity renaming xor → parity

noncomputable section

/-- The crossing labelling of the face with all three bits one. -/
private def cross : Edge Bool Bool Bool := crossing true true true

private def still : Potential Bool Bool Bool :=
  ⟨fun _ => false, fun _ => false, fun _ => false⟩

private theorem cross_defects (a b c : Bool) :
    Omega.Iff (Omega.Eq (d1 cross a b c) Omega.Bool.true) (Antipodal true true true a b c) :=
  (crossing_edges_and_curl true true true).2 a b c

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

namespace CrossingEdgesAndCurl

private abbrev bitSig : Signature := signature Unit (fun _ => Bool) (fun _ => Bool)

private def bitActual : Realization bitSig :=
  realize bitSig (fun _ _ s => s) (fun e => nomatch e)

/-- The first vertex in one occurrence of the crossing labelling is replaced by the bit one. -/
private def bitRejected : Realization bitSig :=
  realize bitSig (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := bitSig
  Law R := ∀ x y z : Omega.Bool,
      Omega.And
        (Omega.And
          (∀ a b, Omega.Iff
            (Omega.Eq ((crossing (R.readout () () x) y z).ab a b) Omega.Bool.true)
            (Omega.And (Omega.Eq a x.not) (Omega.Eq b y.not)))
          (Omega.And
            (∀ a c, Omega.Iff (Omega.Eq ((crossing x y z).ac a c) Omega.Bool.true)
              (Omega.And (Omega.Eq a x.not) (Omega.Eq c z)))
            (∀ b c, Omega.Iff (Omega.Eq ((crossing x y z).bc b c) Omega.Bool.true)
              (Omega.And (Omega.Eq b y) (Omega.Eq c z)))))
        (∀ a b c, Omega.Iff (Omega.Eq (d1 (crossing x y z) a b c) Omega.Bool.true)
          (Antipodal x y z a b c))

private theorem rejected_law : ¬ arena.Law bitRejected := fun h =>
  Bool.noConfusion (show false = true from ((h false false false).1.1 true true).2 ⟨rfl, rfl⟩)

private theorem bit_dependence : ObservationalDependence bitSig bitActual := by
  intro _
  exact ⟨(), false, true, Bool.noConfusion⟩

def source : Registration arena (type_of% @crossing_edges_and_curl) where
  actual := bitActual
  bridge := Iff.rfl
  variation := ⟨@crossing_edges_and_curl, bitRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law bitActual bitRejected rejected_law
  dependence := bit_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@crossing_edges_and_curl) (Realization bitSig) Unit Unit where
  unitName := .str ``crossing_edges_and_curl "audit"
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
  readout := some (realize bitSig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.BinaryCochains.OctahedronRepair
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "body", "body", "fn",
        "arg", "fn", "arg", "fn", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CrossingEdgesAndCurl

namespace OppositeDefectsIff

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (x y z : Omega.Bool) (f : Edge Omega.Bool Omega.Bool Omega.Bool),
      Omega.Iff
        (∀ a b c, Omega.Iff (Omega.Eq (d1 f a b c) Omega.Bool.true) (Antipodal x y z a b c))
        (Omega.Exists fun g : Potential Omega.Bool Omega.Bool Omega.Bool =>
          Edge.Same ((R.readout () () f).add (d0 g)) (crossing x y z))

private theorem no_gradient : ∀ a b c : Bool, parity false (parity a b) = false →
    parity false (parity a c) = false → parity false (parity b c) = true →
    False := by decide

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨g, hab, hac, hbc⟩ := (h true true true cross).1 cross_defects
  exact no_gradient (g.a true) (g.b true) (g.c true) (hab true true) (hac true true)
    (hbc true true)

def source : Registration arena (type_of% @opposite_defects_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@opposite_defects_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@opposite_defects_iff) (Realization sig) Unit Unit where
  unitName := .str ``opposite_defects_iff "audit"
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
    owner := `D5.S3.Combinatorics.BinaryCochains.OctahedronRepair
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OppositeDefectsIff

namespace OppositeDefectsMinimum

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (x y z : Omega.Bool) (f : Edge Omega.Bool Omega.Bool Omega.Bool)
      (_ : ∀ a b c, Omega.Iff (Omega.Eq (d1 f a b c) Omega.Bool.true) (Antipodal x y z a b c)),
      Omega.And
        (Omega.Exists fun g : Potential Omega.Bool Omega.Bool Omega.Bool =>
          Omega.And (Edge.Same (f.add (d0 g)) (crossing x y z))
            (Omega.Eq (weight (f.add (d0 g))) Omega.Nat.zero.succ.succ.succ))
        (∀ g, Omega.Nat.le Omega.Nat.zero.succ.succ.succ
          (weight ((R.readout () () f).add (d0 g))))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show 3 ≤ 0 from (h true true true cross cross_defects).2 still) (by decide)

def source : Registration arena (type_of% @opposite_defects_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@opposite_defects_minimum, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@opposite_defects_minimum) (Realization sig) Unit Unit where
  unitName := .str ``opposite_defects_minimum "audit"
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
    owner := `D5.S3.Combinatorics.BinaryCochains.OctahedronRepair
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "fn",
        "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OppositeDefectsMinimum

end

end Reg.D5.S3.Combinatorics.BinaryCochains.OctahedronRepair
