import D5.S3.Combinatorics.Graph.HoffmanLondon.Problem62Assembly
import D5.S3.Combinatorics.Graph.HoffmanLondon.PathFour
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The count into the fixed target as an observation on connected source graphs. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.HoffmanLondon.Problem62Assembly

open _root_.D5.S3.Combinatorics.Graph.HoffmanLondon
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

universe u

private abbrev signature : Signature where
  Params := Type u
  State V := SimpleGraph V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ _ G => homCount G problem62Target) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Finite V] {G : SimpleGraph V}, G.Connected →
    R.readout () V G =
      problem62Copies * homCount G B +
        problem62Scale ^ Nat.card V * homCount G (pathGraph 4)

private def liftGraph (G : SimpleGraph (Fin 7)) : SimpleGraph (ULift.{u} (Fin 7)) :=
  G.comap (Equiv.ulift : ULift.{u} (Fin 7) ≃ Fin 7)

private def liftGraph_iso (G : SimpleGraph (Fin 7)) : liftGraph.{u} G ≃g G :=
  Iso.comap _ _

private theorem liftGraph_count (G : SimpleGraph (Fin 7)) {W : Type} (H : SimpleGraph W) :
    homCount (liftGraph.{u} G) H = homCount G H :=
  Nat.card_congr ((liftGraph_iso.{u} G).homCongr (Iso.refl (G := H)))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have connected : (liftGraph.{u} (pathGraph 7)).Connected :=
    (liftGraph_iso (pathGraph 7)).connected_iff.mpr (connected_pathGraph_add_one 6)
  have zero := h connected
  change 0 = _ at zero
  rw [liftGraph_count, liftGraph_count, Nat.card_ulift, Nat.card_fin,
    hom_path_seven_b, hom_path_seven_p4] at zero
  norm_num [problem62Copies, problem62Scale] at zero

private theorem actual_dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨ULift.{u} (Fin 7), liftGraph.{u} attachedLeaf, liftGraph.{u} (pathGraph 7), ?_⟩
  change homCount (liftGraph.{u} attachedLeaf) problem62Target ≠
    homCount (liftGraph.{u} (pathGraph 7)) problem62Target
  rw [liftGraph_count, liftGraph_count]
  exact problem62Target_seven_violation.ne

noncomputable def family : Registration arena.{u} (type_of% @problem62Target_count.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem62Target_count.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, ?_, rejected_law⟩
      funext e
      exact nomatch e
    · intro e
      exact nomatch e
  dependence := actual_dependence

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@problem62Target_count.{u}) (Realization signature.{u}) Unit Unit where
  unitName := Lean.Name.str ``problem62Target_count "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ _ G => homCount G problem62Target) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.HoffmanLondon.Problem62Assembly
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Existential

private abbrev Parameters := Σ V : Type, Σ _ : SimpleGraph V, ℕ

private abbrev signature : Signature where
  Params := Parameters
  State p := SimpleGraph (Fin p.2.2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p T => homCount T p.2.1) (fun e => nomatch e)

private noncomputable def rejected : Realization signature :=
  realize signature (fun _ p _ => homCount (pathGraph p.2.2) p.2.1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∃ (V : Type) (_ : Finite V) (H : SimpleGraph V) (α β : ℕ),
      α < β ∧
      (∃ T : SimpleGraph (Fin α), T.IsTree ∧
        R.readout () ⟨V, H, α⟩ T < homCount (pathGraph α) H) ∧
      (∀ (n : ℕ), β ≤ n → ∀ T : SimpleGraph (Fin n), T.IsTree →
        homCount (pathGraph n) H ≤ homCount T H)

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨V, _, H, α, β, _, ⟨T, _, h⟩, _⟩
  exact Nat.lt_irrefl (homCount (pathGraph α) H) h

noncomputable def family : Registration arena (type_of% problem62) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨problem62, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, ?_, rejected_law⟩
      funext e
      exact nomatch e
    · intro e
      exact nomatch e
  dependence := fun _ => ⟨⟨Problem62Vertex, problem62Target, 7⟩,
    attachedLeaf, pathGraph 7, problem62Target_seven_violation.ne⟩

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    problem62 (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``problem62 "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p T => homCount T p.2.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.HoffmanLondon.Problem62Assembly
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Existential

namespace Eventual

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => SimpleGraph (Fin n)) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ T => homCount T problem62Target) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 115 ≤ n → ∀ {T : SimpleGraph (Fin n)}, T.IsTree →
    homCount (pathGraph n) problem62Target ≤ R.readout () n T

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have tree : (pathGraph 115).IsTree := isTree_pathGraph.mpr (by decide)
  have zero := h (n := 115) (by decide) tree
  change homCount (pathGraph 115) problem62Target ≤ 0 at zero
  rw [problem62Target_count tree.connected, homCount_pathFour _ tree.connected tree.isBipartite]
    at zero
  have nonempty : Nonempty {s : Set (Fin 115) // (pathGraph 115).IsIndepSet s} :=
    ⟨⟨∅, by simp⟩⟩
  have positive := Nat.card_pos (α := {s : Set (Fin 115) // (pathGraph 115).IsIndepSet s})
  have hBlowup : 0 <
      problem62Scale ^ Nat.card (Fin 115) *
        (2 * Nat.card {s : Set (Fin 115) // (pathGraph 115).IsIndepSet s}) :=
    Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos (by decide) positive)
  omega

noncomputable def family : Registration arena (type_of% @problem62Target_eventual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem62Target_eventual, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := fun _ => ⟨7, attachedLeaf, pathGraph 7, problem62Target_seven_violation.ne⟩

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@problem62Target_eventual) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``problem62Target_eventual "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ T => homCount T problem62Target) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.HoffmanLondon.Problem62Assembly
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Eventual

end Reg.D5.S3.Combinatorics.Graph.HoffmanLondon.Problem62Assembly
