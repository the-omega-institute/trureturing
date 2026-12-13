import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoHypercube

/-! The regularity premise reads the cardinality of each neighborhood. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoHypercube

open LeanInformationAudit SimpleGraph
open _root_.D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph (Between Median)
open _root_.D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open _root_.D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoHypercube
  (yan_xie_huang_xu_problem_5_1)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

private abbrev signature : Signature.{u + 1, u, 0, 0, 0} :=
  Reg.Support.UniverseSingleReadout.signature (Type u) Set (fun _ => ℕ)

noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ _ neighbors => neighbors.ncard) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena.{u + 1, u, 0, 0, 0} where
  signature := signature
  Law R := ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (r : ℕ), G.Connected →
    (∀ x, R.readout () V (G.neighborSet x) = r) →
    (∃ root : V, ∀ x y, ∃! m, Median G root x y m) →
    Nonempty (G ≃g hypercube r)

private abbrev Two := ULift.{u} Bool

private theorem top_has_root : ∃ root : Two.{u}, ∀ x y, ∃! m,
    Median (⊤ : SimpleGraph Two.{u}) root x y m := by
  refine ⟨⟨false⟩, ?_⟩
  rintro ⟨x⟩ ⟨y⟩
  cases x <;> cases y <;>
    simp [Median, Between, dist_top, ExistsUnique, ULift.ext_iff,
      Bool.forall_bool, ← ULift.forall]

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨iso⟩ := law (⊤ : SimpleGraph Two.{u}) 0 connected_top (fun _ => rfl) top_has_root
  have heq : iso (ULift.up false) = iso (ULift.up true) := Subsingleton.elim _ _
  exact Bool.false_ne_true (congrArg ULift.down (iso.injective heq))

noncomputable def evidence : Registration arena.{u}
    (type_of% (@yan_xie_huang_xu_problem_5_1.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@yan_xie_huang_xu_problem_5_1.{u}, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    let V := Two.{u}
    refine ⟨V, (∅ : Set V), ({ULift.up false} : Set V), ?_⟩
    change (∅ : Set V).ncard ≠ ({ULift.up false} : Set V).ncard
    simp

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@yan_xie_huang_xu_problem_5_1.{u})
    (Realization signature.{u}) Unit Unit := {
  unitName := .str (.str `D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoHypercube
    "yan_xie_huang_xu_problem_5_1") "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoHypercube.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ neighbors => neighbors.ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoHypercube
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoHypercube
