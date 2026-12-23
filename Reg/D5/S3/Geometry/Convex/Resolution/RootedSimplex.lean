import D5.S3.Geometry.Convex.Resolution.RootedSimplex
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Geometry.Convex.Resolution.RootedSimplex

open _root_.D5.S3.Geometry.Convex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u

private abbrev Params :=
  Σ E : Type u, Σ group : AddCommGroup E,
    @Module ℝ E _ group.toAddCommMonoid

private abbrev signature : Signature where
  Params := Params.{u}
  State p := Set p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set p.1
  Anchor := Empty
  finiteAnchor := inferInstance

/-- The observed convex hull is the one in the support-existence hypothesis. -/
private def observe (_ : Unit) (p : Params.{u}) (A : signature.State p) :
    signature.Output () p := by
  letI : AddCommGroup p.1 := p.2.1
  letI : Module ℝ p.1 := p.2.2
  exact convexHull ℝ A

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

private def wholeSpace : Realization signature.{u} :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law f := ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
    [DecidableEq E] {X A : Finset E} {r : E},
    r ∈ X → A ⊆ X → r ∉ A →
    r ∈ f.readout () ⟨E, group, module⟩ (A : Set E) →
    ∃ C : Finset E, C ⊆ A ∧ RootedSimplex X r C

private theorem rejected_law : ¬ arena.{u}.Law wholeSpace := by
  classical
  intro h
  let r : ULift.{u} ℝ := 0
  obtain ⟨C, hC, rooted⟩ := h (X := {r}) (A := ∅) (r := r) (by simp) (by simp) (by simp)
    (Set.mem_univ r)
  have hEmpty : C = ∅ := Finset.subset_empty.mp hC
  simpa [hEmpty] using rooted.support_mem

def exists_rootedSimplex_source :
    Registration arena.{u} (type_of% (@exists_rootedSimplex.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_rootedSimplex.{u}, wholeSpace, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨wholeSpace, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    let r : ULift.{u} ℝ := 0
    refine ⟨⟨ULift.{u} ℝ, inferInstance, inferInstance⟩, ∅, {r}, ?_⟩
    change convexHull ℝ (∅ : Set (ULift.{u} ℝ)) ≠ convexHull ℝ {r}
    rw [convexHull_empty, convexHull_singleton]
    exact Ne.symm (Set.singleton_ne_empty r)

def exists_rootedSimplex_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_rootedSimplex.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.exists_rootedSimplex.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.RootedSimplex.exists_rootedSimplex_source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨exists_rootedSimplex_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.RootedSimplex
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private theorem sample_rooted :
    ∃ (X C : Finset (ULift.{u} ℝ)) (r : ULift.{u} ℝ), RootedSimplex X r C := by
  classical
  let a : ULift.{u} ℝ := ULift.up 0
  let b : ULift.{u} ℝ := ULift.up 2
  let r : ULift.{u} ℝ := ULift.up 1
  let A := ({a, b} : Finset (ULift.{u} ℝ))
  let X := insert r A
  have hrA : r ∉ A := by
    intro hr
    rcases Finset.mem_insert.mp hr with hra | hrb
    · have he : (1 : ℝ) = 0 := congrArg ULift.down hra
      norm_num at he
    · have he : (1 : ℝ) = 2 := congrArg ULift.down (Finset.mem_singleton.mp hrb)
      norm_num at he
  have hrH : r ∈ convexHull ℝ (A : Set (ULift.{u} ℝ)) := by
    rw [show (A : Set (ULift.{u} ℝ)) = {a,b} by simp [A], convexHull_pair]
    have hLine := lineMap_mem_segment a b (𝕜 := ℝ) (t := 1 / 2) (by norm_num)
    have he : AffineMap.lineMap a b (1 / 2 : ℝ) = r := by
      rw [AffineMap.lineMap_apply_module]
      apply ULift.ext
      change (1 - 1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 = 1
      norm_num
    rwa [he] at hLine
  obtain ⟨C, _, hC⟩ := exists_rootedSimplex (Finset.mem_insert_self r A)
    (Finset.subset_insert r A) hrA hrH
  exact ⟨X, C, r, hC⟩

private abbrev WeightParams := Σ E : Type u, E → ℝ

private abbrev weightsSignature : Signature where
  Params := WeightParams.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observeWeight (_ : Unit) (p : WeightParams.{u}) (c : p.1) : ℝ := p.2 c

private def actualWeights : Realization weightsSignature.{u} :=
  realize weightsSignature observeWeight (fun e => nomatch e)

private def zeroWeights : Realization weightsSignature.{u} :=
  realize weightsSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem weights_depend : ObservationalDependence weightsSignature.{u} actualWeights := by
  intro i
  refine ⟨⟨ULift.{u} ℝ, ULift.down⟩, ULift.up 0, ULift.up 1, ?_⟩
  exact zero_ne_one

private abbrev ExchangeParams :=
  Σ E : Type u, Σ group : AddCommGroup E,
    Σ _ : @Module ℝ E _ group.toAddCommMonoid, DecidableEq E

private abbrev exchangeSignature : Signature where
  Params := ExchangeParams.{u}
  State p := Set p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observeExchange (_ : Unit) (p : ExchangeParams.{u}) (A : Set p.1) : Set p.1 := by
  letI : AddCommGroup p.1 := p.2.1
  letI : Module ℝ p.1 := p.2.2.1
  exact convexHull ℝ A

private def exchangeActual : Realization exchangeSignature.{u} :=
  realize exchangeSignature observeExchange (fun e => nomatch e)

private def emptyHull : Realization exchangeSignature.{u} :=
  realize exchangeSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem exchange_depends : ObservationalDependence exchangeSignature.{u} exchangeActual := by
  classical
  intro i
  let r : ULift.{u} ℝ := 0
  refine ⟨⟨ULift.{u} ℝ, inferInstance, inferInstance, inferInstance⟩, ∅, {r}, ?_⟩
  change convexHull ℝ (∅ : Set (ULift.{u} ℝ)) ≠ convexHull ℝ {r}
  rw [convexHull_empty, convexHull_singleton]
  exact Ne.symm (Set.singleton_ne_empty r)

open scoped BigOperators

private abbrev exchangeArena : Arena where
  signature := exchangeSignature.{u}
  Law f := ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E] [eq : DecidableEq E]
    {X C : Finset E} {a b : E}, RootedSimplex X a C → b ∈ convexHull ℝ (C : Set E) →
    ∃ t ∈ C, b ∈ f.readout () ⟨E, group, module, eq⟩ (↑(insert a (C.erase t)) : Set E)

private theorem rooted_exchange_rejects : ¬ exchangeArena.{u}.Law emptyHull := by
  intro h
  obtain ⟨X, C, r, rooted⟩ := @sample_rooted.{u}
  obtain ⟨_, _, he⟩ := h rooted rooted.support_mem
  exact he

def rooted_exchange_source :
    Registration exchangeArena.{u} (type_of% (@rooted_exchange.{u})) where
  actual := exchangeActual
  bridge := Iff.rfl
  variation := ⟨@rooted_exchange.{u}, emptyHull, rooted_exchange_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyHull, ?_, rfl, rooted_exchange_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := exchange_depends

def rooted_exchange_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rooted_exchange.{u}) (Realization exchangeSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.rooted_exchange.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.RootedSimplex.rooted_exchange_source
  realizationSource := none
  generated := false
  arena := .source ⟨exchangeArena.{u}⟩
  objectArena := .source ⟨exchangeArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exchangeArena ⟨rooted_exchange_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exchangeSignature observeExchange (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.RootedSimplex
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev weightsArena : Arena where
  signature := weightsSignature.{u}
  Law f := ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {X C : Finset E} {r : E}, RootedSimplex X r C →
    ∃ w : E → ℝ, (∀ c ∈ C, 0 < f.readout () ⟨E, w⟩ c) ∧
      ∑ c ∈ C, w c = 1 ∧ ∑ c ∈ C, w c • c = r

private theorem positive_weights_rejects : ¬ weightsArena.{u}.Law zeroWeights := by
  intro h
  obtain ⟨X, C, r, rooted⟩ := @sample_rooted.{u}
  obtain ⟨w, hPos, hSum, _⟩ := h rooted
  have hC : C.Nonempty := by
    by_contra hn
    have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he] at hSum
  obtain ⟨c, hc⟩ := hC
  exact (lt_irrefl (0 : ℝ)) (hPos c hc)

def positive_weights_source :
    Registration weightsArena.{u} (type_of% (@RootedSimplex.positive_weights.{u})) where
  actual := actualWeights
  bridge := Iff.rfl
  variation := ⟨@RootedSimplex.positive_weights.{u}, zeroWeights, positive_weights_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroWeights, ?_, rfl, positive_weights_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := weights_depend

def positive_weights_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@RootedSimplex.positive_weights.{u}) (Realization weightsSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.RootedSimplex.positive_weights.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.RootedSimplex.positive_weights_source
  realizationSource := none
  generated := false
  arena := .source ⟨weightsArena.{u}⟩
  objectArena := .source ⟨weightsArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source weightsArena ⟨positive_weights_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize weightsSignature observeWeight (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.RootedSimplex
    definition := none
    coordinates := #[0, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private theorem rooted_card_gt_one {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {X C : Finset E} {r : E} (h : RootedSimplex X r C) : 1 < C.card := by
  by_contra! hl
  rcases Finset.card_le_one.mp hl with hSmall
  by_cases hc : C.Nonempty
  · obtain ⟨c, hc⟩ := hc
    have he : C = {c} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, fun y hy => hSmall y hy c hc⟩
    have hh := h.support_mem
    rw [he] at hh
    have hr : r = c := by simpa using hh
    exact h.root_not_mem (hr.symm ▸ hc)
  · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
    simpa [he] using h.support_mem

private abbrev VertexParams := Σ E : Type u, Finset E

private abbrev vertexSignature : Signature where
  Params := VertexParams.{u}
  State p := {x : p.1 // x ∈ p.2}
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observeVertex (_ : Unit) (p : VertexParams.{u}) (x : vertexSignature.State p) : p.1 := x.val

private def vertexActual : Realization vertexSignature.{u} :=
  realize vertexSignature observeVertex (fun e => nomatch e)

private def constantVertices : Realization vertexSignature.{u} :=
  realize vertexSignature (fun _ p x => by
    classical
    exact if h : Nonempty p.1 then Classical.choice h else x.val) (fun e => nomatch e)

private abbrev independenceArena : Arena where
  signature := vertexSignature.{u}
  Law f := ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {X C : Finset E} {r : E}, RootedSimplex X r C →
    AffineIndependent ℝ (f.readout () ⟨E, C⟩)

private theorem constant_vertices_fail : ¬ independenceArena.{u}.Law constantVertices := by
  classical
  intro h
  obtain ⟨X, C, r, rooted⟩ := @sample_rooted.{u}
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (rooted_card_gt_one rooted)
  have hEqual : constantVertices.readout () ⟨ULift.{u} ℝ, C⟩ ⟨x,hx⟩ =
      constantVertices.readout () ⟨ULift.{u} ℝ, C⟩ ⟨y,hy⟩ := by
    simp [constantVertices, realize, dite_eq_left (show Nonempty ℝ from ⟨0⟩)]
  exact hne (congrArg Subtype.val ((h rooted).injective hEqual))

def affineIndependent_source :
    Registration independenceArena.{u} (type_of% (@RootedSimplex.affineIndependent.{u})) where
  actual := vertexActual
  bridge := Iff.rfl
  variation := ⟨@RootedSimplex.affineIndependent.{u}, constantVertices, constant_vertices_fail⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨constantVertices, ?_, rfl, constant_vertices_fail⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    obtain ⟨X, C, r, rooted⟩ := @sample_rooted.{u}
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (rooted_card_gt_one rooted)
    exact ⟨⟨ULift.{u} ℝ, C⟩, ⟨x,hx⟩, ⟨y,hy⟩, hne⟩

def affineIndependent_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@RootedSimplex.affineIndependent.{u}) (Realization vertexSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.RootedSimplex.affineIndependent.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.RootedSimplex.affineIndependent_source
  realizationSource := none
  generated := false
  arena := .source ⟨independenceArena.{u}⟩
  objectArena := .source ⟨independenceArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source independenceArena ⟨affineIndependent_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize vertexSignature observeVertex (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.RootedSimplex
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Convex.Resolution.RootedSimplex
