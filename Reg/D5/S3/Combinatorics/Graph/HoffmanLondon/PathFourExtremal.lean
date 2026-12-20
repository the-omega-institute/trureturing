import D5.S3.Combinatorics.Graph.HoffmanLondon.PathFourExtremal
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Combinatorics.SimpleGraph.Star
import Reg.Support.DependentFamily

/-! The homomorphism count readout on source graphs with four-vertex path target. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.HoffmanLondon.PathFourExtremal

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
  realize signature (fun _ _ G => homCount G (pathGraph 4)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    G.IsTree → (¬ Nonempty (G ≃g pathGraph (Nat.card V))) →
    homCount (pathGraph (Nat.card V)) (pathGraph 4) < R.readout () V G

private abbrev StarVertex := ULift.{u} (Fin 4)

private def star : SimpleGraph StarVertex.{u} := starGraph (ULift.up 0)

private theorem star_isTree : star.{u}.IsTree := isTree_starGraph _

private theorem star_not_path : ¬ Nonempty (star.{u} ≃g pathGraph (Nat.card StarVertex.{u})) := by
  rw [Nat.card_ulift, Nat.card_fin]
  rintro ⟨e⟩
  let a : StarVertex.{u} := ULift.up 0
  let b : StarVertex.{u} := ULift.up 1
  let c : StarVertex.{u} := ULift.up 2
  let d : StarVertex.{u} := ULift.up 3
  have hb := pathGraph_adj.mp (e.map_adj_iff.mpr
    (starGraph_center_adj (r := a) (v := b) (by decide)))
  have hc := pathGraph_adj.mp (e.map_adj_iff.mpr
    (starGraph_center_adj (r := a) (v := c) (by decide)))
  have hd := pathGraph_adj.mp (e.map_adj_iff.mpr
    (starGraph_center_adj (r := a) (v := d) (by decide)))
  have hbc : (e b).val ≠ (e c).val := fun h => (by decide : b ≠ c) (e.injective (Fin.ext h))
  have hbd : (e b).val ≠ (e d).val := fun h => (by decide : b ≠ d) (e.injective (Fin.ext h))
  have hcd : (e c).val ≠ (e d).val := fun h => (by decide : c ≠ d) (e.injective (Fin.ext h))
  omega

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact (Nat.not_lt_zero _) (h star star_isTree star_not_path)

private theorem actual_dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let P := (pathGraph 4).comap (Equiv.ulift : StarVertex.{u} ≃ Fin 4)
  refine ⟨StarVertex.{u}, P, star, ?_⟩
  have e : P ≃g pathGraph 4 := Iso.comap _ _
  have hP : homCount P (pathGraph 4) = homCount (pathGraph 4) (pathGraph 4) :=
    Nat.card_congr (e.homCongr (Iso.refl (G := pathGraph 4)))
  have h := homCount_pathFour_lt_of_not_iso_pathGraph star star_isTree star_not_path
  rw [Nat.card_ulift, Nat.card_fin, ← hP] at h
  exact h.ne

noncomputable def family :
    Registration arena.{u} (type_of% @homCount_pathFour_lt_of_not_iso_pathGraph.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@homCount_pathFour_lt_of_not_iso_pathGraph.{u}, rejected, rejected_law⟩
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
    (@homCount_pathFour_lt_of_not_iso_pathGraph.{u}) (Realization signature.{u}) Unit Unit where
  unitName := Lean.Name.str ``homCount_pathFour_lt_of_not_iso_pathGraph "__information_unit"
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
    (fun _ _ G => homCount G (pathGraph 4)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.HoffmanLondon.PathFourExtremal
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.HoffmanLondon.PathFourExtremal
