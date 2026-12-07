import D5.S3.LinearAlgebra.CoincidentGaugeKernel
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.LinearAlgebra.CoincidentGaugeKernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.LinearAlgebra.CoincidentGaugeKernel

noncomputable section

universe k v w g

-- Preserve the four independently quantified source universes.
set_option linter.checkUnivs false

private abbrev Parameters :=
  Σ K : Type k, Σ V : Type v, Σ W : Type w, Σ G : Type g,
    Σ d : DivisionRing K,
    Σ av : AddCommGroup V, Σ mv : @Module K V d.toSemiring av.toAddCommMonoid,
    Σ aw : AddCommGroup W, Σ mw : @Module K W d.toSemiring aw.toAddCommMonoid,
    Σ ag : AddCommGroup G, Σ mg : @Module K G d.toSemiring ag.toAddCommMonoid,
    Σ _ : @LinearEquiv K K d.toSemiring d.toSemiring (RingHom.id K) (RingHom.id K) _ _ V W
      av.toAddCommMonoid aw.toAddCommMonoid mv mw,
    @LinearMap K K d.toSemiring d.toSemiring (RingHom.id K) G W
      ag.toAddCommMonoid aw.toAddCommMonoid mg mw

private abbrev State (p : Parameters.{k,v,w,g}) : Type (max v g) :=
  match p with
  | ⟨K, V, _, G, d, av, mv, _, _, ag, mg, _⟩ =>
    @LinearMap K K d.toSemiring d.toSemiring (RingHom.id K) V G
      av.toAddCommMonoid ag.toAddCommMonoid mv mg

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{k,v,w,g} State (fun _ => ℕ)

private def observation (p : Parameters.{k,v,w,g}) : State p → ℕ :=
  match p with
  | ⟨K, _, _, _, _, _, _, _, _, _, _, P, A⟩ =>
    fun C => Module.finrank K (gaugeResidual P A C).range

private def actual : Realization signature.{k,v,w,g} :=
  realize signature (fun _ p C => observation p C) (fun e => nomatch e)

private def erased : Realization signature.{k,v,w,g} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{k,v,w,g}
  Law R := ∀ {K : Type k} {V : Type v} {W : Type w} {G : Type g} [d : DivisionRing K]
    [av : AddCommGroup V] [mv : Module K V] [aw : AddCommGroup W] [mw : Module K W]
    [ag : AddCommGroup G] [mg : Module K G] [FiniteDimensional K G]
    (P : V ≃ₗ[K] W) (A : G →ₗ[K] W) (C : V →ₗ[K] G),
    Module.finrank K (coincidentSymbol P A C).ker +
      R.readout () ⟨K, V, W, G, d, av, mv, aw, mw, ag, mg, P, A⟩ C =
      2 * Module.finrank K G

private abbrev Scalar := ULift.{k} ℚ

private abbrev Line := ULift.{v} ℚ

private def identify : Line.{v} ≃ₗ[Scalar.{k}] Line.{w} where
  toFun x := ⟨x.down⟩
  invFun x := ⟨x.down⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem line_finrank : Module.finrank Scalar.{k} Line.{g} = 1 := by
  rw [← (identify.{k,k,g}).finrank_eq, Module.finrank_self]

private def fixture : Parameters.{k,v,w,g} :=
  ⟨Scalar, Line.{v}, Line.{w}, Line.{g}, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    identify.{k,v,w}, (identify.{k,g,v}.trans identify.{k,v,w}).toLinearMap⟩

private theorem erased_fails : ¬ arena.{k,v,w,g}.Law erased := by
  intro law
  have finite : FiniteDimensional Scalar.{k} Line.{g} := (identify.{k,k,g}).finiteDimensional
  have h := law identify.{k,v,w} (0 : Line.{g} →ₗ[Scalar.{k}] Line.{w})
    (0 : Line.{v} →ₗ[Scalar.{k}] Line.{g})
  have truth := kernel_rank_defect identify.{k,v,w} (0 : Line.{g} →ₗ[Scalar.{k}] Line.{w})
    (0 : Line.{v} →ₗ[Scalar.{k}] Line.{g})
  change Module.finrank Scalar.{k}
    (coincidentSymbol identify.{k,v,w} (0 : Line.{g} →ₗ[Scalar.{k}] Line.{w}) 0).ker + 0 =
      2 * Module.finrank Scalar.{k} Line.{g} at h
  have residual : gaugeResidual identify.{k,v,w}
      (0 : Line.{g} →ₗ[Scalar.{k}] Line.{w}) (0 : Line.{v} →ₗ[Scalar.{k}] Line.{g}) =
      LinearMap.id := by
    simp only [gaugeResidual, LinearMap.zero_comp, add_zero]
  rw [residual, LinearMap.range_id, finrank_top, line_finrank] at truth
  rw [line_finrank] at h
  omega

private theorem dependence : ObservationalDependence signature.{k,v,w,g} actual := by
  intro _
  refine ⟨fixture, 0, -identify.{k,g,v}.symm.toLinearMap, ?_⟩
  change Module.finrank Scalar.{k}
      (gaugeResidual identify.{k,v,w}
        (identify.{k,g,v}.trans identify.{k,v,w}).toLinearMap 0).range ≠
    Module.finrank Scalar.{k}
      (gaugeResidual identify.{k,v,w}
        (identify.{k,g,v}.trans identify.{k,v,w}).toLinearMap
        (-identify.{k,g,v}.symm.toLinearMap)).range
  have hz : gaugeResidual identify.{k,v,w}
      (identify.{k,g,v}.trans identify.{k,v,w}).toLinearMap
      (-identify.{k,g,v}.symm.toLinearMap) = 0 := by
    apply LinearMap.ext
    intro x
    change x + -identify.{k,g,v}.symm (identify.{k,g,v} x) = 0
    simp
  have hid : gaugeResidual identify.{k,v,w}
      (identify.{k,g,v}.trans identify.{k,v,w}).toLinearMap 0 = LinearMap.id := by
    simp only [gaugeResidual, LinearMap.zero_comp, add_zero]
  rw [hid, hz, LinearMap.range_id, LinearMap.range_zero, finrank_top, finrank_bot, line_finrank]
  decide

def source : Registration arena.{k,v,w,g} (type_of% @kernel_rank_defect.{k,v,w,g}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernel_rank_defect.{k,v,w,g}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_rank_defect.{k,v,w,g}) (Realization signature.{k,v,w,g}) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.CoincidentGaugeKernel.kernel_rank_defect.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.CoincidentGaugeKernel.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{k,v,w,g}⟩
  objectArena := .source ⟨arena.{k,v,w,g}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{k,v,w,g} ⟨source.{k,v,w,g}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p C => observation p C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.CoincidentGaugeKernel
    definition := none
    coordinates := #[0, 1, 2, 3, 12, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.LinearAlgebra.CoincidentGaugeKernel
