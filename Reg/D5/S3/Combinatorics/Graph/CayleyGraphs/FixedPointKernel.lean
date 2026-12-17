import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.CayleyGraphs.FixedPointKernel
import Mathlib.Algebra.Group.ULift
import Reg.Support.DependentFamily

/-! Observe the action of the first component of each connection on the point type. -/

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FixedPointKernel

open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.FixedPointKernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
noncomputable section
universe u v

abbrev Parameter :=
  Σ (G : Type u) (X : Type v) (group : Group G) (_action : @MulAction G X group.toMonoid)
    (C : Set (G × G)), C

abbrev signature : Signature where
  Params := Parameter.{u,v}
  State p := p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v} :=
  realize signature (fun _ ⟨_, _, _, action, _, c⟩ x => letI := action; c.val.1 • x) (fun e => nomatch e)

def rejected : Realization signature.{u,v} :=
  realize signature (fun _ p x =>
    Classical.choice (show Nonempty p.2.1 from ⟨x⟩)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v}
  Law r := ∀ {G : Type u} {X : Type v} [group : Group G] [action : MulAction G X]
    [Fintype X] [Nontrivial X] [MulAction.IsMultiplyPretransitive G X 2]
    (C : Set (G × G)) [Finite C]
    (_stable : ∀ g : G, ∀ c : G × G, c ∈ C ↔ MulAut.conj (g, g) c ∈ C)
    (_oneFixed : ∀ c : C, ∃! x : X, r.readout () ⟨G, X, group, action, C, c⟩ x = x),
    ∃ f : G × G → ℂ, f ≠ 0 ∧ ∀ z, adjacency C f z = 0

private abbrev SampleG := ULift.{u} (Equiv.Perm (Fin 2))
private abbrev SampleX := ULift.{v} (Fin 2)

private instance : MulAction SampleG.{u} SampleX.{v} where
  smul g x := ⟨g.down x.down⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem sample_two_transitive :
    MulAction.IsMultiplyPretransitive SampleG.{u} SampleX.{v} 2 := by
  rw [MulAction.is_two_pretransitive_iff]
  intro x y a b hxy hab
  have hx : x.down ≠ y.down := fun h => hxy (ULift.ext h)
  have ha : a.down ≠ b.down := fun h => hab (ULift.ext h)
  let : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 2)) (Fin 2) 2 :=
    Equiv.Perm.isMultiplyPretransitive _ _
  obtain ⟨g, hgx, hgy⟩ := (MulAction.is_two_pretransitive_iff.mp inferInstance :
    ∀ {x y a b : Fin 2}, x ≠ y → a ≠ b →
      ∃ g : Equiv.Perm (Fin 2), g • x = a ∧ g • y = b) hx ha
  exact ⟨⟨g⟩, ULift.ext hgx, ULift.ext hgy⟩

private abbrev sampleC : Set (SampleG.{u} × SampleG.{u}) := {1}

private theorem sample_stable (g : SampleG.{u}) (c : SampleG.{u} × SampleG.{u}) :
    c ∈ sampleC ↔ MulAut.conj (g,g) c ∈ sampleC := by
  change c = 1 ↔ MulAut.conj (g,g) c = 1
  simpa only [map_one] using ((MulAut.conj (g, g)).injective.eq_iff (a := c) (b := 1)).symm

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  classical
  intro h
  let G := SampleG.{u}
  let X := SampleX.{v}
  let : MulAction.IsMultiplyPretransitive G X 2 := sample_two_transitive
  have fixed (c : sampleC.{u}) :
      ∃! x : X, rejected.readout () ⟨G, X, inferInstance, inferInstance, sampleC, c⟩ x = x := by
    let hn : Nonempty X := inferInstance
    refine ⟨Classical.choice hn, ?_, ?_⟩
    · rfl
    · intro y hy
      exact hy.symm
  obtain ⟨f, hf, hz⟩ := @h G X inferInstance inferInstance inferInstance inferInstance
    inferInstance sampleC inferInstance sample_stable fixed
  apply hf
  funext z
  change f z = 0
  have he := hz z
  change (letI := Fintype.ofFinite sampleC.{u}; ∑ c : sampleC.{u}, f (c.val * z)) = 0 at he
  let : Fintype sampleC.{u} := Fintype.ofFinite _
  let : Unique sampleC.{u} :=
    { default := ⟨1, rfl⟩
      uniq := fun c => Subtype.ext c.property }
  have hdefault : (default : sampleC.{u}).val = 1 := (default : sampleC.{u}).property
  simpa only [Fintype.sum_unique, hdefault, one_mul] using he

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro i
  let G := SampleG.{u}
  let X := SampleX.{v}
  refine ⟨⟨G, X, inferInstance, inferInstance, sampleC, ⟨1,rfl⟩⟩, ⟨0⟩, ⟨1⟩, ?_⟩
  intro he
  have h := congrArg ULift.down he
  change (0 : Fin 2) = 1 at h
  exact zero_ne_one h

def sourceEvidence : Registration arena.{u,v}
    (type_of% @cayleyKernel_of_uniqueFixedPoint.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cayleyKernel_of_uniqueFixedPoint, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cayleyKernel_of_uniqueFixedPoint.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FixedPointKernel.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FixedPointKernel.sourceEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceEvidence.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨_, _, _, action, _, c⟩ x => letI := action; c.val.1 • x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.FixedPointKernel
    definition := none
    coordinates := #[0, 1, 7, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "arg", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FixedPointKernel
