import D5.S3.Analysis.KovalyovOddBernoulli
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Order.ULift

/-! Source-bound audit of the exponential readout in the inequality conjunct. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analysis.KovalyovOddBernoulli

open _root_.D5.S3.Analysis.KovalyovOddBernoulli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

private abbrev Params :=
  Σ F : Type u, Σ field : Field F, Σ order : LinearOrder F, @FieldExponential F field order

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u} (fun p => p.1) (fun p => p.1)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p z => @FieldExponential.exp p.1 p.2.1 p.2.2.1 p.2.2.2 z)
    (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ p _ =>
    letI : Field p.1 := p.2.1
    0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R :=
    ∀ {F : Type u} [field : Field F] [order : LinearOrder F] [IsStrictOrderedRing F]
      (e : FieldExponential F) {n : ℕ} (_hn : Odd n)
      (_lower : ∀ u, truncExp n u ≤ e.exp u)
      (x y : F) (hx : -1 < x) (_hy : (n : F) < y),
      truncBinom n y x ≤ R.readout () ⟨F, field, order, e⟩
        (y * e.log (1 + x) (by linarith)) ∧
      (truncBinom n y x = e.exp (y * e.log (1 + x) (by linarith)) ↔ x = 0)

private abbrev LiftedReal := ULift.{u} ℝ

local instance : LinearOrder LiftedReal.{u} :=
  LinearOrder.lift' ULift.down ULift.down_injective

local instance : IsStrictOrderedRing LiftedReal.{u} :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) Iff.rfl Iff.rfl

private def realExponential : FieldExponential LiftedReal.{u} where
  exp z := ULift.up (Real.exp z.down)
  positive z := Real.exp_pos z.down
  add z w := congrArg ULift.up (Real.exp_add z.down w.down)
  strictMono := fun _ _ h => Real.exp_strictMono h
  ontoPositive b hb := ⟨ULift.up (Real.log b.down), ULift.down_injective (Real.exp_log hb)⟩

open scoped Nat

private theorem realLower (z : LiftedReal.{u}) : truncExp 1 z ≤ realExponential.exp z := by
  have hs : truncExp 1 z = 1 + z := by simp [truncExp, Finset.sum_range_succ]
  rw [hs]
  change 1 + z.down ≤ Real.exp z.down
  simpa only [add_comm] using Real.add_one_le_exp z.down

private theorem erasedFails : ¬ arena.{u}.Law erased := by
  intro h
  have hbad := (h realExponential odd_one realLower 0 2 (by norm_num) (by norm_num)).1
  change truncBinom 1 (2 : LiftedReal.{u}) 0 ≤ 0 at hbad
  have hs : truncBinom 1 (2 : LiftedReal.{u}) 0 = 1 := by
    simp [truncBinom, falling, Finset.sum_range_succ]
  rw [hs] at hbad
  exact (not_le_of_gt zero_lt_one) hbad

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨LiftedReal.{u}, inferInstance, inferInstance, realExponential⟩, 0, 1, ?_⟩
  exact (realExponential.strictMono (show (0 : LiftedReal.{u}) < 1 from zero_lt_one)).ne

def source : Registration arena.{u} (type_of% @question_5_4.{u}) where
  actual := realize signature (fun _ p z => @FieldExponential.exp p.1 p.2.1 p.2.2.1 p.2.2.2 z)
    (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨question_5_4, erased, erasedFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erasedFails
  dependence := dependence

def question_5_4_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@question_5_4.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Analysis.KovalyovOddBernoulli.question_5_4_unit
  realizationName := `Reg.D5.S3.Analysis.KovalyovOddBernoulli.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p z => @FieldExponential.exp p.1 p.2.1 p.2.2.1 p.2.2.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.KovalyovOddBernoulli
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Analysis.KovalyovOddBernoulli
