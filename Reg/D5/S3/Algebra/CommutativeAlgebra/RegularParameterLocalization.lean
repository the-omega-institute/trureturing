import D5.S3.Algebra.CommutativeAlgebra.RegularParameterLocalization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! Observation of the element inverted in the self-injectivity conclusion. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.RegularParameterLocalization

open _root_.D5.S3.Algebra.CommutativeAlgebra.RegularParameterLocalization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Ideal IsLocalRing

noncomputable section

universe u

private abbrev parameterSignature := signature (Type u) (fun R => R) (fun R => R)

private abbrev TestRing := PowerSeries (ULift.{u} ℚ)

private def actual : Realization parameterSignature.{u} :=
  realize parameterSignature (fun _ _ t => t) (fun e => nomatch e)

private def rejectedParameter (R : Type u) (t : R) : R := by
  classical
  exact if h : TestRing.{u} = R then h ▸ (1 : TestRing.{u}) else t

private def rejected : Realization parameterSignature.{u} :=
  realize parameterSignature (fun _ R t => rejectedParameter R t) (fun e => nomatch e)

private abbrev localizationArena : Arena where
  signature := parameterSignature.{u}
  Law obs := ∀ {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {t : R},
    t ∈ maximalIdeal R → Function.Injective (fun x : R => t * x) →
    ∀ [IsArtinianRing (R ⧸ Ideal.span ({t} : Set R))],
    Module.Injective (R ⧸ Ideal.span ({t} : Set R)) (R ⧸ Ideal.span ({t} : Set R)) →
    Module.Injective (Localization.Away (obs.readout () R t : R))
      (Localization.Away (obs.readout () R t : R))

private theorem rejected_fails : ¬ localizationArena.{u}.Law rejected := by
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
    (Module.injective_of_isSemisimpleRing (TestRing.{u} ⧸ Ideal.span ({t} : Set TestRing.{u})) _)
  have hone : rejectedParameter TestRing.{u} t = 1 := by
    classical
    simp [rejectedParameter]
  change Module.Injective (Localization.Away (rejectedParameter TestRing.{u} t))
    (Localization.Away (rejectedParameter TestRing.{u} t)) at hinj
  let _ : Module.Injective (Localization.Away (1 : TestRing.{u}))
      (Localization.Away (1 : TestRing.{u})) :=
    Eq.mp (congrArg (fun a : TestRing.{u} =>
      Module.Injective (Localization.Away a) (Localization.Away a)) hone) hinj
  let e := (IsLocalization.atOne TestRing.{u} (Localization.Away (1 : TestRing.{u}))).symm
    |>.toRingEquiv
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
  simp [t] at this

private theorem dependence : ObservationalDependence parameterSignature.{u} actual := by
  intro _
  exact ⟨TestRing.{u}, (0 : TestRing.{u}), (1 : TestRing.{u}), zero_ne_one⟩

def localizationSource :
    Registration localizationArena.{u} (type_of% @injective_away.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨injective_away, rejected, rejected_fails⟩
  sensitivity := sensitivity localizationArena.Law actual rejected rejected_fails
  dependence := dependence

def localizationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@injective_away.{u}) (Realization parameterSignature.{u}) Unit Unit where
  unitName := .str ``injective_away "audit"
  realizationName := ``localizationSource
  realizationSource := none
  generated := false
  arena := .source ⟨localizationArena⟩
  objectArena := .source ⟨localizationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source localizationArena ⟨localizationSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize parameterSignature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.RegularParameterLocalization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn", "fn", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.RegularParameterLocalization
