import D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesMinimalPrimes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Observation of Laurent extension followed by contraction to the Rees ring. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesMinimalPrimes

open _root_.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesMinimalPrimes
open _root_.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesGenericFiber
open _root_.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesSpecialFiber
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Polynomial

noncomputable section

universe u

private abbrev Parameters := Σ S : Type u, Σ inst : CommRing S, letI := inst; Ideal S[X]

private abbrev SourceIdeal (p : Parameters.{u}) : Type u :=
  letI := p.2.1
  Ideal (p.1[X] ⧸ p.2.2)

private abbrev ReesIdeal (p : Parameters.{u}) : Type u :=
  letI := p.2.1
  Ideal (degreeRees p.2.2)

private abbrev componentSignature := signature Parameters.{u} SourceIdeal ReesIdeal

private def observedContraction (p : Parameters.{u}) (b : SourceIdeal p) : ReesIdeal p :=
  letI := p.2.1
  (b.map LaurentPolynomial.C).comap (algebraMap (degreeRees p.2.2) (LaurentPolynomial _))

private def actual : Realization componentSignature.{u} :=
  realize componentSignature (fun _ p b => observedContraction p b) (fun e => nomatch e)

private def rejected : Realization componentSignature.{u} :=
  realize componentSignature (fun _ p _ => letI := p.2.1; (⊤ : ReesIdeal p)) (fun e => nomatch e)

private abbrev componentArena : Arena where
  signature := componentSignature.{u}
  Law R := ∀ {S : Type u} [inst : CommRing S] (I : Ideal S[X]),
    minimalPrimes (degreeRees I) = R.readout () ⟨S, inst, I⟩ '' minimalPrimes (S[X] ⧸ I)

private abbrev TestField := ULift.{u} ℚ

private theorem rejected_fails : ¬ componentArena.{u}.Law rejected := by
  intro law
  let I : Ideal TestField.{u}[X] := ⊥
  obtain ⟨b, hb⟩ := Ideal.nonempty_minimalPrimes (R := TestField.{u}[X] ⧸ I)
    (I := ⊥) bot_ne_top
  have htop : (⊤ : Ideal (degreeRees I)) ∈ minimalPrimes (degreeRees I) := by
    rw [law I]
    exact ⟨b, hb, rfl⟩
  exact htop.isPrime.ne_top rfl

private theorem dependence : ObservationalDependence componentSignature.{u} actual := by
  intro _
  let I : Ideal TestField.{u}[X] := ⊥
  refine ⟨⟨TestField.{u}, inferInstance, I⟩, ⊥, ⊤, ?_⟩
  change observedContraction ⟨TestField.{u}, inferInstance, I⟩ ⊥ ≠
    observedContraction ⟨TestField.{u}, inferInstance, I⟩ ⊤
  unfold observedContraction
  simp only [Ideal.map_bot, Ideal.map_top, Ideal.comap_top]
  intro h
  have hmem : (1 : degreeRees I) ∈ (⊥ : Ideal (LaurentPolynomial (TestField.{u}[X] ⧸ I))).comap
      (algebraMap (degreeRees I) _) := h.symm ▸ Submodule.mem_top
  exact one_ne_zero (by simpa only [Ideal.mem_comap, map_one, Submodule.mem_bot] using hmem :
    (1 : LaurentPolynomial (TestField.{u}[X] ⧸ I)) = 0)

def componentSource : Registration componentArena.{u} (type_of% @minimalPrimes_degreeRees.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨minimalPrimes_degreeRees, rejected, rejected_fails⟩
  sensitivity := sensitivity componentArena.Law actual rejected rejected_fails
  dependence := dependence

def componentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minimalPrimes_degreeRees.{u}) (Realization componentSignature.{u}) Unit Unit where
  unitName := .str ``minimalPrimes_degreeRees "audit"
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
    (fun _ p b => observedContraction p b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesMinimalPrimes
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesMinimalPrimes
