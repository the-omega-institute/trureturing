import D5.S3.HomologicalAlgebra.HeTubbenhauerTensorPowerSummand
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.PUnit
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.HomologicalAlgebra.HeTubbenhauerTensorPowerSummand
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.HomologicalAlgebra.HeTubbenhauerTensorPowerSummand

noncomputable section

universe u v w

-- The captured dictionaries are the dependency closure of the selected coordinates.
private abbrev Params :=
  Σ k : Type u, Σ M : Type v, Σ V : Type w,
    Σ f : Field k, Σ m : Monoid M, Σ g : AddCommGroup V,
    Σ a : @Module k V f.toSemiring g.toAddCommMonoid,
    @Representation k M V f.toSemiring m g.toAddCommMonoid a

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u,v,w} (fun _ => ℕ)
    (fun _ => ℕ)

private def actual : Realization signature.{u,v,w} :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def rejected : Realization signature.{u,v,w} :=
  realize signature (fun _ _ n => n + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law R := ∀ (k : Type u) (M : Type v) (V : Type w)
    [f : Field k] [IsAlgClosed k] [m : Monoid M] [Finite M]
    [g : AddCommGroup V] [a : Module k V] [FiniteDimensional k V]
    (ρ : Representation k M V),
    (∀ s : M, ρ s = 1 → s = 1) →
      ∃ n : ℕ, HasIndSummand ρ (R.readout () ⟨k, M, V, f, m, g, a, ρ⟩ n)

private theorem source_bridge : (type_of% @result.{u,v,w}) ↔ arena.{u,v,w}.Law actual :=
  Iff.rfl

private abbrev FixtureField := AlgebraicClosure (ULift.{u} ℚ)
private abbrev FixtureMonoid := PUnit.{v+1}
private abbrev FixtureSpace := PUnit.{w+1}

private def fixtureRep : Representation FixtureField.{u} FixtureMonoid.{v} FixtureSpace.{w} :=
  Representation.trivial _ _ _

private theorem fixture_reflects (s : FixtureMonoid.{v}) (_ : fixtureRep.{u,v,w} s = 1) :
    s = 1 := Subsingleton.elim _ _

private def fixture : Params.{u,v,w} :=
  ⟨FixtureField.{u}, FixtureMonoid.{v}, FixtureSpace.{w}, inferInstance, inferInstance,
    inferInstance, inferInstance, fixtureRep⟩

private theorem fixture_nonzero_degree (n : ℕ) (hn : n ≠ 0) :
    ¬ HasIndSummand fixtureRep.{u,v,w} n := by
  intro h
  unfold HasIndSummand at h
  obtain ⟨L, _, _, hL, _⟩ := h
  have hzero : (LinearMap.id : TensorPower FixtureField.{u} n FixtureSpace.{w} →ₗ[FixtureField.{u}]
      TensorPower FixtureField.{u} n FixtureSpace.{w}) = 0 := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change PiTensorProduct.tprod FixtureField.{u} x = 0
    exact (PiTensorProduct.tprod FixtureField.{u}).map_coord_zero (m := x)
      (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) (Subsingleton.elim _ _)
  apply hL
  apply (Submodule.eq_bot_iff L).mpr
  intro x _
  simpa only [LinearMap.id_apply, LinearMap.zero_apply] using LinearMap.congr_fun hzero x

private theorem rejected_fails : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  obtain ⟨n, hn⟩ := h FixtureField.{u} FixtureMonoid.{v} FixtureSpace.{w}
    fixtureRep.{u,v,w} fixture_reflects.{u,v,w}
  change HasIndSummand fixtureRep.{u,v,w} (n + 1) at hn
  exact fixture_nonzero_degree.{u,v,w} (n + 1) (Nat.succ_ne_zero n) hn

private theorem dependence : ObservationalDependence signature.{u,v,w} actual := by
  intro role
  exact ⟨fixture.{u,v,w}, 0, 1, Nat.zero_ne_one⟩

def evidence : Registration arena.{u,v,w} (type_of% @result.{u,v,w}) where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.{u,v,w}.mp (@result.{u,v,w}), rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result.{u,v,w}) (Realization signature.{u,v,w}) Unit Unit where
  unitName := `D5.S3.HomologicalAlgebra.HeTubbenhauerTensorPowerSummand.result.__information_unit
  realizationName := `Reg.D5.S3.HomologicalAlgebra.HeTubbenhauerTensorPowerSummand.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨evidence.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.HeTubbenhauerTensorPowerSummand
    definition := some {
      owner := `D5.S3.HomologicalAlgebra.HeTubbenhauerTensorPowerSummand
      name := `D5.S3.HomologicalAlgebra.HeTubbenhauerTensorPowerSummand.claim
      path := #[] }
    coordinates := #[0, 1, 2, 10]
    readouts := #[{
      -- Select the quantified degree `n` in `HasIndSummand ρ n`.
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.HomologicalAlgebra.HeTubbenhauerTensorPowerSummand
