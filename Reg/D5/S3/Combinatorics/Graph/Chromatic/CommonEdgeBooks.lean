import D5.S3.Combinatorics.Graph.Chromatic.CommonEdgeBooks
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The palette-size observation in the proper-coloring polynomial characterization. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Graph.Chromatic.CommonEdgeBooks

open Polynomial
open _root_.D5.S3.Combinatorics.Graph.Chromatic.CommonEdgeBooks
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev Pages := Σ _ : ℕ, ℕ

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Pages (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ s q => coloringCount s.1 s.2 q) (fun a => nomatch a)

def shifted : Realization signature :=
  realize signature (fun _ s q => coloringCount s.1 s.2 q + 1) (fun a => nomatch a)

def arena : Arena where
  signature := signature
  Law r := ∀ m n : ℕ,
    (∀ Q : ℝ[X], (∀ q : ℕ, Q.eval (q : ℝ) = r.readout () ⟨m, n⟩ q) ↔ Q = p m n) ∧
    BookProperties m n

private theorem shifted_fails : ¬ arena.Law shifted := by
  intro h
  have hh := (((h 0 0).1 (p 0 0)).2 rfl) 0
  change (p 0 0).eval ((0 : ℕ) : ℝ) = coloringCount 0 0 0 + 1 at hh
  have hzero := (((common_edge_books 0 0).1 (p 0 0)).2 rfl) 0
  rw [← hzero] at hh
  linarith

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨0, 0⟩, 0, 2, ?_⟩
  change coloringCount 0 0 0 ≠ coloringCount 0 0 2
  have he := ((common_edge_books 0 0).1 (p 0 0)).2 rfl
  rw [← he 0, ← he 2]
  norm_num [p]

def source : Registration arena (type_of% (@common_edge_books)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@common_edge_books, shifted, shifted_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual shifted shifted_fails
  dependence := actual_depends

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@common_edge_books) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Chromatic.CommonEdgeBooks.common_edge_books.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chromatic.CommonEdgeBooks.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ s q => coloringCount s.1 s.2 q)
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chromatic.CommonEdgeBooks
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "fn", "arg", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Chromatic.CommonEdgeBooks
