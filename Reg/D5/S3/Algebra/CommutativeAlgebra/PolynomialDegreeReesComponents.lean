import D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesComponents
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Observation of the Krull dimension of the degree Rees ring. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesComponents

open _root_.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesComponents
open _root_.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesSpecialFiber
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Polynomial

noncomputable section

universe u v

private abbrev RingParameters := Σ S : Type v, CommRing S

private abbrev SourceIdeal (p : RingParameters.{v}) : Type v :=
  letI := p.2
  Ideal p.1[X]

private abbrev componentSignature := signature RingParameters.{v} SourceIdeal (fun _ => WithBot ℕ∞)

private def observedDimension (p : RingParameters.{v}) (I : SourceIdeal p) : WithBot ℕ∞ :=
  letI := p.2
  ringKrullDim (degreeRees I)

private def actual : Realization componentSignature.{v} :=
  realize componentSignature (fun _ p I => observedDimension p I) (fun e => nomatch e)

private def rejected : Realization componentSignature.{v} :=
  realize componentSignature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev componentArena : Arena where
  signature := componentSignature.{v}
  Law obs := ∀ (k : Type u) (S : Type v) [Field k] [inst : CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] (I : Ideal S[X]) (r : ℕ)
    (_ : ∀ b ∈ minimalPrimes (S[X] ⧸ I), ringKrullDim ((S[X] ⧸ I) ⧸ b) = r)
    (P : Ideal (degreeRees I)) (_ : P ∈ minimalPrimes (degreeRees I)),
    ringKrullDim (degreeRees I ⧸ P) = (r : WithBot ℕ∞) + 1 ∧
      ringKrullDim (degreeRees I ⧸ P) = obs.readout () ⟨S, inst⟩ I ∧
      ∃ Q : Ideal (degreeRees I), Q ∈ (fiberIdeal I).minimalPrimes ∧ P ≤ Q

private abbrev TestRing := ULift.{v} ℚ

private theorem rejected_fails : ¬ componentArena.{u,v}.Law rejected := by
  intro law
  let k := ULift.{u} ℚ
  let S := TestRing.{v}
  let f : k →+* S := (RingHom.id ℚ).ulift
  let : Algebra k S := f.toAlgebra
  have hf : Function.Surjective f := fun y => ⟨⟨y.down⟩, rfl⟩
  let : Algebra.FiniteType k S :=
    RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_surjective f hf)
  let I : Ideal S[X] := ⊥
  let T := S[X] ⧸ I
  let : IsDomain T := (RingEquiv.quotientBot S[X]).toMulEquiv.isDomain S[X]
  have hr (b : Ideal T) (hb : b ∈ minimalPrimes T) : ringKrullDim (T ⧸ b) = 1 := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hb
    rw [hb, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot T),
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S[X]),
      Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (R := degreeRees I) (I := ⊥) bot_ne_top
  let : P.IsPrime := hP.isPrime
  have hbot : ringKrullDim (degreeRees I ⧸ P) = ⊥ := (law k S I 1 hr P hP).2.1
  exact (ne_of_gt ((show (⊥ : WithBot ℕ∞) < 0 by simp).trans_le
    ringKrullDim_nonneg_of_nontrivial)) hbot

private theorem dependence : ObservationalDependence componentSignature.{v} actual := by
  intro _
  let S := TestRing.{v}
  let I : Ideal S[X] := ⊥
  let J : Ideal S[X] := ⊤
  refine ⟨⟨S, inferInstance⟩, I, J, ?_⟩
  change ringKrullDim (degreeRees I) ≠ ringKrullDim (degreeRees J)
  let : IsDomain (S[X] ⧸ I) := (RingEquiv.quotientBot S[X]).toMulEquiv.isDomain S[X]
  let : Subsingleton (S[X] ⧸ J) := Ideal.Quotient.subsingleton_iff.mpr rfl
  rw [ringKrullDim_eq_bot_of_subsingleton (R := degreeRees J)]
  exact ne_of_gt ((show (⊥ : WithBot ℕ∞) < 0 by simp).trans_le
    ringKrullDim_nonneg_of_nontrivial)

def componentSource : Registration componentArena.{u,v}
    (type_of% @minimalPrime_degreeRees_fullDimension_incidence.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨minimalPrime_degreeRees_fullDimension_incidence, rejected, rejected_fails⟩
  sensitivity := sensitivity componentArena.Law actual rejected rejected_fails
  dependence := dependence

def componentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minimalPrime_degreeRees_fullDimension_incidence.{u,v})
    (Realization componentSignature.{v}) Unit Unit where
  unitName := .str ``minimalPrime_degreeRees_fullDimension_incidence "audit"
  realizationName := ``componentSource
  realizationSource := none
  generated := false
  arena := .source ⟨componentArena⟩
  objectArena := .source ⟨componentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source componentArena ⟨componentSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize componentSignature
    (fun _ p I => observedDimension p I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesComponents
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesComponents
