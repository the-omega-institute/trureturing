import D5.S3.Analytic.RationalPoleIndependence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.checkUnivs false

open scoped Polynomial

namespace Reg.D5.S3.Analytic.RationalPoleIndependence

open _root_.D5.S3.Analytic.RationalPoleIndependence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u v

private abbrev Parameters := Σ K : Type u, Σ _ : Field K, Type v

private abbrev family (p : Parameters.{u,v}) :=
  letI : Field p.1 := p.2.1
  p.2.2 → RatFunc p.1

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u,v} family family

private def actual : Realization signature.{u,v} :=
  realize signature (fun _ _ f => f) (fun e => nomatch e)

private def erased : Realization signature.{u,v} :=
  realize signature (fun _ p _ =>
    letI : Field p.1 := p.2.1
    fun _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {K : Type u} [field : Field K] {ι : Type v} (f : ι → RatFunc K)
    (point : ι → K) (order priority : ι → ℕ)
    (_hpos : ∀ i, 0 < order i)
    (_hpole : ∀ i, ∃ p q : K[X], p.eval (point i) ≠ 0 ∧ q.eval (point i) ≠ 0 ∧
      f i = algebraMap K[X] (RatFunc K) p /
        ((RatFunc.X - RatFunc.C (point i)) ^ order i * algebraMap K[X] (RatFunc K) q))
    (_hsame : ∀ i j, j ≠ i → priority j ≤ priority i → point j = point i → order j < order i)
    (_hother : ∀ i j, point j ≠ point i → priority j ≤ priority i →
      ∃ p q : K[X], q.eval (point i) ≠ 0 ∧
        f j = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q),
    LinearIndependent K (R.readout () ⟨K, field, ι⟩ f)

private theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro law
  let K := ULift.{u} ℚ
  let localModule : Module K (RatFunc K) := Algebra.toModule
  let ι := PUnit.{v+1}
  have h := @law K inferInstance ι (fun _ => (RatFunc.X : RatFunc K)⁻¹)
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => Nat.one_pos)
    (fun _ => ⟨1, 1, by simp, by simp, by simp [one_div]⟩)
    (fun i j hne _ _ => (hne (Subsingleton.elim j i)).elim)
    (fun i j hne _ => (hne rfl).elim)
  exact (h.ne_zero (PUnit.unit : ι)) rfl

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  let K := ULift.{u} ℚ
  let ι := PUnit.{v+1}
  refine ⟨⟨K, inferInstance, ι⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change (fun _ : ι => (0 : RatFunc K)) ≠ fun _ => 1
  intro h
  exact zero_ne_one (congrFun h PUnit.unit)

def source : Registration arena.{u,v} (type_of% @linearIndependent_of_poles.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@linearIndependent_of_poles.{u,v}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@linearIndependent_of_poles.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.RationalPoleIndependence.poleIndependenceUnit
  realizationName := `Reg.D5.S3.Analytic.RationalPoleIndependence.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.RationalPoleIndependence
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.RationalPoleIndependence
