import D5.S3.Geometry.Distances.LineAnchorDistances
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of a squared distance along a tree and in a triangle. The three statements with
integer arithmetic in the text are not registered here. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Geometry.Distances.LineAnchorDistances

open _root_.D5.S3.Geometry.Distances.LineAnchorDistances
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega

noncomputable section

/-- The sequence that is 1 at the third index and 0 elsewhere. -/
private def edge : Nat → Int
  | 2 => 1
  | _ => 0

private abbrev sigTree : Signature :=
  signature (Σ _ : Nat → Nat, Nat → Int) (fun _ => Nat) (fun _ => Int)

private def actualTree : Realization sigTree :=
  realize sigTree (fun _ q i => TwoAnchors.distance q.2 i.succ (q.1 i.succ)) (fun e => nomatch e)

/-- Every squared distance is replaced by -1. -/
private def rejectedTree : Realization sigTree :=
  realize sigTree (fun _ _ _ => (-1 : Int)) (fun e => nomatch e)

private theorem dependenceTree : ObservationalDependence sigTree actualTree := by
  intro ⟨⟩
  exact ⟨⟨fun _ => 0, edge⟩, 0, 1,
    fun h => absurd (show (0 : Int) = 1 from h) (by decide)⟩

private abbrev sigTriangle : Signature :=
  signature (Unit) (fun _ => Int) (fun _ => Int)

private def actualTriangle : Realization sigTriangle :=
  realize sigTriangle (fun _ _ d => CubicAmbiguity.distance CubicAmbiguity.simple d 0 1) (fun e =>
    nomatch e)

/-- Every squared distance is replaced by 0. -/
private def rejectedTriangle : Realization sigTriangle :=
  realize sigTriangle (fun _ _ _ => (0 : Int)) (fun e => nomatch e)

private theorem dependenceTriangle : ObservationalDependence sigTriangle actualTriangle := by
  intro ⟨⟩
  exact ⟨(), (0 : Int), (1 : Int), fun h => absurd h (by decide)⟩

namespace TreeDistancesHideRepetition

private abbrev arena : Arena where
  signature := sigTree
  Law observed := ∀ (n : Omega.Nat) (parent : Omega.Nat → Omega.Nat)
      (_ : ∀ i : Omega.Nat, Omega.Nat.lt (parent i.succ) i.succ),
      Omega.Exists (fun s : Omega.Nat → Omega.Int => Omega.Exists (fun t : Omega.Nat → Omega.Int =>
        Omega.And (∀ i j, Omega.Eq (s i) (s j) → Omega.Eq i j)
          (Omega.And
            (Omega.Exists (fun i => Omega.Exists (fun j =>
              Omega.And (Omega.And (Omega.Nat.lt i 3) (Omega.Nat.lt j 3))
                (Omega.And (Omega.Not (Omega.Eq i j)) (Omega.Eq (t i) (t j))))))
            (∀ i, Omega.Nat.lt i n.succ.succ →
              Omega.Eq (observed.readout () ⟨parent, s⟩ i)
                (TwoAnchors.distance t i.succ (parent i.succ))))))

private theorem rejected_law : ¬ arena.Law rejectedTree := fun h => by
  obtain ⟨_, t, _, _, same⟩ := h 0 (fun _ => 0) fun _ => Nat.succ_pos _
  have e : (-1 : Int) = TwoAnchors.distance t 1 0 := same 0 (Nat.succ_pos _)
  exact absurd (show (0 : Int) ≤ -1 by
    rw [e]
    exact mul_self_nonneg _) (by decide)

def source : Registration arena (type_of% @tree_distances_hide_repetition) where
  actual := actualTree
  bridge := Iff.rfl
  variation := ⟨@tree_distances_hide_repetition, rejectedTree, rejected_law⟩
  sensitivity := sensitivity arena.Law actualTree rejectedTree rejected_law
  dependence := dependenceTree

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tree_distances_hide_repetition) (Realization sigTree) Unit Unit where
  unitName := .str ``tree_distances_hide_repetition "audit"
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
  readout := some (realize sigTree (fun _ q i => TwoAnchors.distance q.2 i.succ (q.1 i.succ)) (fun
    e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Distances.LineAnchorDistances
    definition := none
    coordinates := #[1, 3]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "body",
        "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TreeDistancesHideRepetition

namespace TriangleDistancesHideRepetition

private abbrev arena : Arena where
  signature := sigTriangle
  Law observed := ∀ (d : Omega.Int),
      Omega.And
        (Omega.And
          (Omega.Eq (observed.readout () () d)
            (CubicAmbiguity.distance CubicAmbiguity.repeated d 0 1))
          (Omega.And
            (Omega.Eq (CubicAmbiguity.distance CubicAmbiguity.simple d 1 2)
              (CubicAmbiguity.distance CubicAmbiguity.repeated d 1 2))
            (Omega.And
              (Omega.Eq (CubicAmbiguity.distance CubicAmbiguity.simple d 0 2)
                (CubicAmbiguity.distance CubicAmbiguity.repeated d 0 2))
              (Omega.And
                (Omega.Eq (CubicAmbiguity.distance CubicAmbiguity.simple d 0 3)
                  (CubicAmbiguity.distance CubicAmbiguity.repeated d 0 3))
                (Omega.And
                  (Omega.Eq (CubicAmbiguity.distance CubicAmbiguity.simple d 3 4)
                    (CubicAmbiguity.distance CubicAmbiguity.repeated d 3 4))
                  (Omega.Eq (CubicAmbiguity.distance CubicAmbiguity.simple d 0 4)
                    (CubicAmbiguity.distance CubicAmbiguity.repeated d 0 4)))))))
        (Omega.And
          (∀ i j : Omega.Nat, Omega.Nat.lt i 5 → Omega.Nat.lt j 5 →
            Omega.Eq (CubicAmbiguity.simple i) (CubicAmbiguity.simple j) → Omega.Eq i j)
          (Omega.Eq (CubicAmbiguity.repeated 1) (CubicAmbiguity.repeated 4)))

private theorem rejected_law : ¬ arena.Law rejectedTriangle := fun h =>
  absurd (h 1).1.1 (by decide)

def source : Registration arena (type_of% @triangle_distances_hide_repetition) where
  actual := actualTriangle
  bridge := Iff.rfl
  variation := ⟨@triangle_distances_hide_repetition, rejectedTriangle, rejected_law⟩
  sensitivity := sensitivity arena.Law actualTriangle rejectedTriangle rejected_law
  dependence := dependenceTriangle

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@triangle_distances_hide_repetition) (Realization sigTriangle) Unit Unit where
  unitName := .str ``triangle_distances_hide_repetition "audit"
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
  readout := some (realize sigTriangle (fun _ _ d => CubicAmbiguity.distance CubicAmbiguity.simple
    d 0 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Distances.LineAnchorDistances
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TriangleDistancesHideRepetition

end

end Reg.D5.S3.Geometry.Distances.LineAnchorDistances
