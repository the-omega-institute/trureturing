import D5.S3.Combinatorics.Graph.SpanningTree.HaProblem41
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Cardinality readouts for the degree-sum spanning-tree criteria. -/

namespace Reg.D5.S3.Combinatorics.Graph.SpanningTree.HaProblem41

open _root_.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph Finset LeanInformationAudit
set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u
noncomputable section

local instance {V : Type u} (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

abbrev cardSignature : Signature where
  Params := Type u
  State p := Finset p
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization cardSignature.{u} :=
  realize cardSignature (fun _ _ I => I.card)
    (fun e => nomatch e)

def bad : Realization cardSignature.{u} :=
  realize cardSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := cardSignature.{u}
  Law O := ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ},
    2 ≤ k → G.Connected →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → O.readout () V I = k + 1 →
      (k + 1 : ℤ) * ((Fintype.card V : ℤ) - 2) + k ≤
        (k : ℤ) * (∑ v ∈ I, G.degree v : ℕ)) →
    ∃ T ≤ G, T.IsTree ∧ AdjacentDegreeBound k T

theorem star_obstruction :
    ¬ ∃ T ≤ starGraph (ULift.up (0 : Fin 5) : ULift.{u} (Fin 5)),
      T.IsTree ∧ AdjacentDegreeBound 2 T := by
  rintro ⟨T, hle, ht, hb⟩
  let c : ULift.{u} (Fin 5) := ULift.up 0
  let a : ULift.{u} (Fin 5) := ULift.up 1
  have he : T = starGraph c :=
    (isTree_iff_minimal_connected.mp (isTree_starGraph c)).eq_of_le ht.connected hle
  subst T
  have hca : (starGraph c).Adj c a := starGraph_center_adj (by decide)
  have h := hb hca
  have hd : (starGraph c).degree c = 4 := by
    rw [degree_starGraph_center]
    simp
  have ha := ((starGraph c).degree_pos_iff_exists_adj a).mpr ⟨c, hca.symm⟩
  simp only [← ncard_neighborSet] at h hd ha
  omega

private theorem bad_law : ¬ arena.{u}.Law bad := by
  intro h
  apply star_obstruction
  apply h (k := 2) (by decide) (connected_starGraph _)
  intro I _ hi
  change 0 = 2 + 1 at hi
  exact False.elim ((by decide : ¬ ((0 : ℕ) = 2 + 1)) hi)

theorem card_dependence : ObservationalDependence cardSignature.{u} actual := by
  intro _
  refine ⟨ULift.{u} (Fin 1), {ULift.up 0}, ∅, ?_⟩
  simp [actual, realize]

theorem rejected_sensitivity (A : Arena) (act rej : Realization A.signature)
    [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor] (hr : ¬ A.Law rej) :
    Sensitivity A act := by
  constructor
  · intro i
    refine ⟨rej, fun j hj => (hj (Subsingleton.elim j i)).elim, ?_, hr⟩
    funext e
    exact isEmptyElim e
  · intro e
    exact isEmptyElim e

def family : Registration arena.{u} (type_of% @ha_problem_4_1.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ha_problem_4_1, bad, bad_law⟩
  sensitivity := rejected_sensitivity _ _ _ bad_law
  dependence := card_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ha_problem_4_1.{u}) (Realization cardSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension.ha_problem_4_1.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SpanningTree.HaProblem41.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSignature.{u}
    (fun _ _ I => I.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpanningTree.HaProblem41
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain",
        "body", "body", "domain", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev integerArena : Arena where
  signature := cardSignature.{u}
  Law O := ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ},
    2 ≤ k → G.Connected →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → O.readout () V I = k + 1 →
      (Fintype.card V - 2) + (Fintype.card V - 2) / k + 1 ≤
        ∑ v ∈ I, G.degree v) →
    ∃ T ≤ G, T.IsTree ∧ AdjacentDegreeBound k T

private theorem bad_integer_law : ¬ integerArena.{u}.Law bad := by
  intro h
  apply star_obstruction
  apply h (k := 2) (by decide) (connected_starGraph _)
  intro I _ hi
  change 0 = 2 + 1 at hi
  exact False.elim ((by decide : ¬ ((0 : ℕ) = 2 + 1)) hi)

def integerFamily : Registration integerArena.{u} (type_of% @exists_bounded_spanning_tree_of_integer_degree_sum.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_bounded_spanning_tree_of_integer_degree_sum, bad, bad_integer_law⟩
  sensitivity := rejected_sensitivity _ _ _ bad_integer_law
  dependence := card_dependence

def integerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_bounded_spanning_tree_of_integer_degree_sum.{u}) (Realization cardSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension.exists_bounded_spanning_tree_of_integer_degree_sum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SpanningTree.HaProblem41.integerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨integerArena.{u}⟩
  objectArena := .source ⟨integerArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source integerArena.{u} ⟨integerFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSignature.{u}
    (fun _ _ I => I.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpanningTree.HaProblem41
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain",
        "body", "body", "domain", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.SpanningTree.HaProblem41
