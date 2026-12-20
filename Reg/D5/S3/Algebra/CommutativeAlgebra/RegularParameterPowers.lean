import D5.S3.Algebra.CommutativeAlgebra.RegularParameterPowers
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! Observation of the generator of the ideal in the power-quotient conclusion. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.RegularParameterPowers

open _root_.D5.S3.Algebra.CommutativeAlgebra.RegularParameterPowers
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Ideal IsLocalRing

noncomputable section

universe u

private abbrev Parameters := Σ R : Type u, Σ _ : CommRing R, R

private abbrev powerSignature := signature Parameters.{u} (fun _ => ℕ) (fun p => p.1)

private def observedPower (p : Parameters.{u}) (d : ℕ) : p.1 :=
  letI := p.2.1
  p.2.2 ^ (d + 1)

private def actual : Realization powerSignature.{u} :=
  realize powerSignature (fun _ p d => observedPower p d) (fun e => nomatch e)

private def rejected : Realization powerSignature.{u} :=
  realize powerSignature (fun _ p _ => letI := p.2.1; (0 : p.1)) (fun e => nomatch e)

private abbrev powerArena : Arena where
  signature := powerSignature.{u}
  Law obs := ∀ {R : Type u} [inst : CommRing R] [IsLocalRing R] [IsNoetherianRing R] {t : R},
    t ∈ maximalIdeal R → Function.Injective (fun x : R => t * x) →
    ∀ [IsArtinianRing (R ⧸ Ideal.span ({t} : Set R))],
    Module.Injective (R ⧸ Ideal.span ({t} : Set R)) (R ⧸ Ideal.span ({t} : Set R)) →
    ∀ d : ℕ, Module.Injective
      (R ⧸ Ideal.span ({obs.readout () ⟨R, inst, t⟩ d} : Set R))
      (R ⧸ Ideal.span ({obs.readout () ⟨R, inst, t⟩ d} : Set R))

private abbrev TestRing := PowerSeries (ULift.{u} ℚ)

private theorem rejected_fails : ¬ powerArena.{u}.Law rejected := by
  intro law
  let t : TestRing.{u} := PowerSeries.X
  have hmax : maximalIdeal TestRing.{u} = Ideal.span {t} := PowerSeries.maximalIdeal_eq_span_X
  have ht : t ∈ maximalIdeal TestRing.{u} := hmax.symm ▸ mem_span_singleton_self t
  have hreg : Function.Injective (fun x : TestRing.{u} => t * x) :=
    fun _ _ h => mul_left_cancel₀ PowerSeries.X_ne_zero h
  have : (Ideal.span ({t} : Set TestRing.{u})).IsMaximal :=
    hmax ▸ maximalIdeal.isMaximal TestRing.{u}
  let : Field (TestRing.{u} ⧸ Ideal.span ({t} : Set TestRing.{u})) := Ideal.Quotient.field _
  have hinj := law ht hreg
    (Module.injective_of_isSemisimpleRing (TestRing.{u} ⧸ Ideal.span ({t} : Set TestRing.{u})) _) 0
  change Module.Injective
    (TestRing.{u} ⧸ Ideal.span ({0} : Set TestRing.{u}))
    (TestRing.{u} ⧸ Ideal.span ({0} : Set TestRing.{u})) at hinj
  let e := (Ideal.quotEquivOfEq (R := TestRing.{u}) Ideal.span_singleton_zero).trans
    (RingEquiv.quotientBot TestRing.{u})
  have hinjR : Module.Injective TestRing.{u} TestRing.{u} :=
    Module.Injective.of_ringEquiv e e.toSemilinearEquiv
  let mulT := LinearMap.toSpanSingleton TestRing.{u} TestRing.{u} t
  have hmulT : Function.Injective mulT := by
    intro x y h
    apply hreg
    simpa only [mulT, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm t] using h
  obtain ⟨g, hg⟩ := hinjR.out mulT hmulT (LinearMap.id : TestRing.{u} →ₗ[TestRing.{u}] TestRing.{u})
  have hgt : g t = 1 := by simpa [mulT] using hg 1
  have hmul : g t = t * g 1 := by simpa only [smul_eq_mul, mul_one] using g.map_smul t 1
  have := congrArg PowerSeries.constantCoeff (hmul.symm.trans hgt)
  simpa [t] using this

private theorem dependence : ObservationalDependence powerSignature.{u} actual := by
  intro _
  refine ⟨⟨TestRing.{u}, inferInstance, PowerSeries.X⟩, 0, 1, ?_⟩
  intro heq
  have hcoeff := congrArg (PowerSeries.coeff 1) heq
  simp [actual, realize, observedPower, PowerSeries.coeff_X_pow] at hcoeff

def powerSource :
    Registration powerArena.{u} (type_of% @injective_quotient_span_pow.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨injective_quotient_span_pow, rejected, rejected_fails⟩
  sensitivity := sensitivity powerArena.Law actual rejected rejected_fails
  dependence := dependence

def powerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@injective_quotient_span_pow.{u}) (Realization powerSignature.{u}) Unit Unit where
  unitName := .str ``injective_quotient_span_pow "audit"
  realizationName := ``powerSource
  realizationSource := none
  generated := false
  arena := .source ⟨powerArena⟩
  objectArena := .source ⟨powerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source powerArena ⟨powerSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize powerSignature (fun _ p d => observedPower p d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.RegularParameterPowers
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn", "fn", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.RegularParameterPowers
