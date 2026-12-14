import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.PathDegreeSum
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

/-! Dependent family witnesses for the finite graph bounds. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.PathDegreeSum

open _root_.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset SimpleGraph
open scoped BigOperators

universe u

noncomputable section

abbrev signature : Signature where
  Params := Σ V : Type u, SimpleGraph V
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature.{u} :=
  realize signature (fun _ p S => ∑ x ∈ S, count p.2 x S) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev generalArena : Arena where
  signature := signature.{u}
  Law r := ∀ {V : Type u} {G : SimpleGraph V} {S : Finset V} {m : ℕ},
    5 ≤ m → m ≤ 7 → (¬ pathGraph m ⊑ G.induce (↑S : Set V)) →
    r.readout () ⟨V, G⟩ S ≤ (m - 2) * S.card

abbrev remainderArena : Arena where
  signature := signature.{u}
  Law r := ∀ {V : Type u} {G : SimpleGraph V} {S : Finset V},
    (¬ pathGraph 7 ⊑ G.induce (↑S : Set V)) →
    r.readout () ⟨V, G⟩ S + S.card % 6 ≤ 5 * S.card

private theorem rejected_general : ¬ generalArena.{u}.Law rejected := by
  classical
  intro h
  have hpath : ¬ pathGraph 5 ⊑ (⊥ : SimpleGraph (ULift.{u} (Fin 2))).induce
      (↑(∅ : Finset (ULift.{u} (Fin 2))) : Set (ULift.{u} (Fin 2))) := by
    rintro ⟨f⟩
    exact notMem_empty _ (f 0).property
  have he := h (by decide : 5 ≤ 5) (by decide : 5 ≤ 7) hpath
  exact (by decide : ¬ (1 : ℕ) ≤ 3 * 0) he

private theorem rejected_remainder : ¬ remainderArena.{u}.Law rejected := by
  classical
  intro h
  have hpath : ¬ pathGraph 7 ⊑ (⊥ : SimpleGraph (ULift.{u} (Fin 2))).induce
      (↑(∅ : Finset (ULift.{u} (Fin 2))) : Set (ULift.{u} (Fin 2))) := by
    rintro ⟨f⟩
    exact notMem_empty _ (f 0).property
  have he := h hpath
  exact (by decide : ¬ (1 : ℕ) + 0 % 6 ≤ 5 * 0) he

private theorem dependence : ObservationalDependence signature.{u} actual := by
  classical
  intro role
  let x : ULift.{u} (Fin 2) := ⟨0⟩
  let y : ULift.{u} (Fin 2) := ⟨1⟩
  have hxy : x ≠ y := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)
  refine ⟨⟨ULift.{u} (Fin 2), ⊤⟩, ∅, {x, y}, ?_⟩
  change (∑ a ∈ (∅ : Finset (ULift.{u} (Fin 2))), count ⊤ a ∅) ≠
    ∑ a ∈ ({x, y} : Finset (ULift.{u} (Fin 2))), count ⊤ a {x, y}
  have hpos : 0 < count (⊤ : SimpleGraph (ULift.{u} (Fin 2))) x {x, y} := by
    apply card_pos.mpr
    exact ⟨y, mem_neighborsIn.mpr ⟨by simp, hxy⟩⟩
  rw [sum_empty, sum_insert (show x ∉ ({y} : Finset (ULift.{u} (Fin 2))) by simpa using hxy),
    sum_singleton]
  omega

private theorem sensitive (law : Realization signature.{u} → Prop) (h : ¬ law rejected) :
    Sensitivity ⟨signature, law⟩ actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, rfl, h⟩
    intro j he
    exact (he (Subsingleton.elim _ _)).elim
  · intro i
    exact nomatch i

def generalEvidence : Registration generalArena.{u} (type_of% @sum_count_le_of_no_short_path.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sum_count_le_of_no_short_path, rejected, rejected_general⟩
  sensitivity := sensitive generalArena.Law rejected_general
  dependence := dependence

def remainderEvidence : Registration remainderArena.{u}
    (type_of% @sum_count_add_mod_six_le_of_no_pathSeven.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sum_count_add_mod_six_le_of_no_pathSeven, rejected, rejected_remainder⟩
  sensitivity := sensitive remainderArena.Law rejected_remainder
  dependence := dependence

def generalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_count_le_of_no_short_path.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.sum_count_le_of_no_short_path.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.PathDegreeSum.generalEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨generalArena⟩
  objectArena := .source ⟨generalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source generalArena ⟨generalEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p S => ∑ x ∈ S, count p.2 x S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.PathDegreeSum
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def remainderAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_count_add_mod_six_le_of_no_pathSeven.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.sum_count_add_mod_six_le_of_no_pathSeven.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.PathDegreeSum.remainderEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨remainderArena⟩
  objectArena := .source ⟨remainderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source remainderArena ⟨remainderEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p S => ∑ x ∈ S, count p.2 x S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.PathDegreeSum
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.PathDegreeSum
