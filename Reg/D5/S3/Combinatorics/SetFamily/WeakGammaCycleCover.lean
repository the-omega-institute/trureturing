import D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The two predicates are observed over the complete arbitrary-carrier telescope. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover

universe u

abbrev sourceScope := type_of% (@no_weakGammaCycle_iff_finiteConnectedCover.{u})

abbrev signature : DependentFamily.Signature where
  Params := Type u
  State V := Set (Set V)
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature
    (fun role _ H => if role then FiniteConnectedCoverProperty H else WeakGammaCycle H)
    (fun e => nomatch e)

def rejected : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : DependentFamily.Arena where
  signature := signature.{u}
  Law R := ∀ (V : Type u) (H : Set (Set V)),
    (¬ R.readout false V H) ↔ R.readout true V H

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := Iff.rfl

private theorem empty_no_cycle (V : Type u) : ¬ WeakGammaCycle (∅ : Set (Set V)) := by
  rintro ⟨k, hk, Y, a, hY, _⟩
  exact hY 0 (by omega)

private theorem empty_cover (V : Type u) : FiniteConnectedCoverProperty (∅ : Set (Set V)) :=
  (no_weakGammaCycle_iff_finiteConnectedCover _).mp (empty_no_cycle V)

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hh := h (ULift.{u} (Fin 3)) ∅
  change (¬ False) ↔ False at hh
  exact hh.mp not_false

def intervention (i : Bool) : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature
    (fun j V H => if j = i then ¬ actual.readout j V H else actual.readout j V H)
    (fun e => nomatch e)

private theorem intervention_law (i : Bool) : ¬ arena.{u}.Law (intervention i) := by
  intro h
  have hh := h (ULift.{u} (Fin 3)) ∅
  have hc := empty_cover (ULift.{u} (Fin 3))
  have hn := empty_no_cycle (ULift.{u} (Fin 3))
  cases i <;> simp [intervention, actual, DependentFamily.realize, hc, hn] at hh

private abbrev TriangleV := ULift.{u} (Fin 3)

private def triangle : Set (Set TriangleV.{u}) :=
  Set.range fun i : Fin 3 => {v | v.down ≠ i}

private def triangleY (i : ℕ) : Set TriangleV.{u} :=
  {v | v.down ≠ Fin.ofNat 3 i}

private def triangleA (i : ℕ) : TriangleV.{u} := ULift.up (Fin.ofNat 3 (i + 2))

private theorem triangle_cycle : WeakGammaCycle triangle.{u} := by
  refine ⟨3, by omega, triangleY, triangleA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨Fin.ofNat 3 i, rfl⟩
  · intro i hi j hj heq
    change i < 3 at hi
    change j < 3 at hj
    have hfin : Fin.ofNat 3 i = Fin.ofNat 3 j := by
      by_contra hne
      have hmem : (ULift.up (Fin.ofNat 3 i) : TriangleV) ∈ triangleY j := hne
      rw [← heq] at hmem
      exact hmem rfl
    have := congrArg Fin.val hfin
    simpa [Fin.ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  · intro i hi j hj heq
    change i < 3 at hi
    change j < 3 at hj
    have hh := congrArg (fun v : TriangleV => v.down.val) heq
    dsimp [triangleA] at hh
    omega
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [triangleA, triangleY]
  · intro j hj hj0 hj1
    have : j = 2 := by omega
    subst j
    simp [triangleA, triangleY]
  · intro j hj hj1 hj2
    have : j = 0 := by omega
    subst j
    simp [triangleA, triangleY]

private theorem dependence : DependentFamily.ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨TriangleV, ∅, triangle, ?_⟩
  cases i
  · change WeakGammaCycle (∅ : Set (Set TriangleV)) ≠ WeakGammaCycle triangle
    intro heq
    exact empty_no_cycle TriangleV (Eq.mpr heq triangle_cycle)
  · change FiniteConnectedCoverProperty (∅ : Set (Set TriangleV)) ≠
      FiniteConnectedCoverProperty triangle
    intro heq
    exact ((no_weakGammaCycle_iff_finiteConnectedCover triangle).mpr
      (Eq.mp heq (empty_cover TriangleV))) triangle_cycle

def familyEvidence : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@no_weakGammaCycle_iff_finiteConnectedCover.{u}),
    rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨intervention i, ?_, rfl, intervention_law i⟩
      intro j hj
      funext V H
      simp [intervention, DependentFamily.realize, hj]
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@no_weakGammaCycle_iff_finiteConnectedCover.{u})
      (DependentFamily.Realization signature.{u}) Bool Unit where
  unitName := `D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover.no_weakGammaCycle_iff_finiteConnectedCover.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover.familyEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature.{u}
    (fun role _ H => if role then FiniteConnectedCoverProperty H else WeakGammaCycle H)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }, {
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover
