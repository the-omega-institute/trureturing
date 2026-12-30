import D5.S3.Analytic.Convexity.QuadraticMidpointInjectivity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.Normed.Operator.Mul

/-! The exact source readouts select the convex domain and the base point. -/

namespace Reg.D5.S3.Analytic.Convexity.QuadraticMidpointInjectivity

open _root_.D5.S3.Analytic.Convexity.QuadraticMidpointInjectivity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Set Filter
open scoped Topology

set_option autoImplicit false
universe u v
noncomputable section

private abbrev R := ULift.{u} ℝ
private abbrev T := ULift.{v} ℝ

private theorem lift_ne_one : (0 : R.{u}) ≠ 1 := by
  intro h
  exact zero_ne_one (congrArg ULift.down h)

namespace ConvexDomain

private abbrev sig := signature (Type u) Set Set

private def actual : Realization sig.{u} := realize sig (fun _ _ U => U) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ U => Classical.choice ⟨U⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law read :=
    ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      (B : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] F) (c : F)
      (U : Set E) (_ : IsOpen U) (_ : Convex ℝ U),
      InjOn (quad B A c) (read.readout () E U) ↔
        ∀ x ∈ U, Function.Injective (fderiv ℝ (quad B A c) x)

private theorem bad : ¬ arena.{u,v}.Law erased.{u} := by
  intro law
  let B : R.{u} →L[ℝ] R.{u} →L[ℝ] T.{v} := 0
  let A : R.{u} →L[ℝ] T.{v} := 0
  have he := (law B A 0 ∅ isOpen_empty convex_empty).2 (by simp)
  have he' : InjOn (quad B A 0) (erased.{u}.readout () R.{u} univ) := he
  have hc := (law B A 0 univ isOpen_univ (convex_univ : Convex ℝ (univ : Set R.{u}))).1 he'
  have hi := hc 0 (mem_univ _)
  have eq : fderiv ℝ (quad B A 0) 0 = 0 := by
    have h : quad B A (0 : T.{v}) = fun _ => 0 := by ext x; simp [quad, B, A]
    rw [h]
    exact fderiv_const_apply _
  rw [eq] at hi
  exact lift_ne_one (hi (by simp))

def source : Registration arena.{u,v} (type_of% @open_convex_injective_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@open_convex_injective_iff.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    refine ⟨R.{u}, ∅, univ, ?_⟩
    intro h
    change (∅ : Set R.{u}) = univ at h
    have hm : (0 : R.{u}) ∈ (∅ : Set R.{u}) := h.symm ▸ mem_univ _
    exact hm.elim

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@open_convex_injective_iff.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``open_convex_injective_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ U => U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Convexity.QuadraticMidpointInjectivity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ConvexDomain

namespace LocalPoint

private abbrev sig := signature (Type u) id id

private def actual : Realization sig.{u} := realize sig (fun _ _ x => x) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ x => Classical.choice ⟨x⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law read :=
    ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
      (B : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] F) (c : F) (x : E),
      (∃ U ∈ 𝓝 x, InjOn (quad B A c) U) ↔
        Function.Injective (fderiv ℝ (quad B A c) (read.readout () E x))

private def down : R.{u} →L[ℝ] ℝ := ContinuousLinearEquiv.ulift.toContinuousLinearMap
private def up : ℝ →L[ℝ] T.{v} := ContinuousLinearEquiv.ulift.symm.toContinuousLinearMap

private def square : R.{u} →L[ℝ] R.{u} →L[ℝ] T.{v} :=
  ((ContinuousLinearMap.smulRightL ℝ R.{u} T.{v}) down).comp (up.comp down)

private theorem square_fderiv (x : R.{u}) :
    fderiv ℝ (quad square.{u,v} 0 0) x = (2 * x.down) • (up.{v}.comp down.{u}) := by
  have h := square.{u,v}.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  have he : square.{u,v}.precompR R.{u} (id x) (ContinuousLinearMap.id ℝ R.{u}) +
      square.{u,v}.precompL R.{u} (ContinuousLinearMap.id ℝ R.{u}) (id x) =
      (2 * x.down) • (up.{v}.comp down.{u}) := by
    ext z
    change z.down * x.down + x.down * z.down = (2 * x.down) * z.down
    ring
  have hq : quad square.{u,v} 0 0 = fun y => square (id y) (id y) := by ext y; simp [quad]
  rw [hq, ← he]
  exact h.fderiv

private theorem bad : ¬ arena.{u,v}.Law erased.{u} := by
  let _ : FiniteDimensional ℝ R.{u} :=
    (ContinuousLinearEquiv.ulift : R.{u} ≃L[ℝ] ℝ).symm.toLinearEquiv.finiteDimensional
  intro law
  have hn : Function.Injective (fderiv ℝ (quad square.{u,v} 0 0) 1) := by
    rw [square_fderiv]
    intro x y h
    have e := congrArg ULift.down h
    change (2 * 1) * x.down = (2 * 1) * y.down at e
    exact ULift.ext (by linarith)
  have hthen := (locally_injective_iff square.{u,v} 0 0 1).2 hn
  have he := (law square.{u,v} 0 0 1).1 hthen
  have he' : Function.Injective (fderiv ℝ (quad square.{u,v} 0 0)
      (erased.{u}.readout () R.{u} (0 : R.{u}))) := he
  have he0 := (locally_injective_iff square.{u,v} 0 0 0).1 ((law square.{u,v} 0 0 0).2 he')
  rw [square_fderiv] at he0
  exact lift_ne_one (he0 (by simp))

def source : Registration arena.{u,v} (type_of% @locally_injective_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@locally_injective_iff.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨R.{u}, (0 : R.{u}), (1 : R.{u}), lift_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@locally_injective_iff.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``locally_injective_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Convexity.QuadraticMidpointInjectivity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LocalPoint

end

end Reg.D5.S3.Analytic.Convexity.QuadraticMidpointInjectivity
