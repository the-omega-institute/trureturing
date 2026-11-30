import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! The group algebra readout for the degree-zero invariant criterion. -/

set_option autoImplicit false

open scoped TensorProduct
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading

noncomputable section

universe u

structure Observation where
  K : Type u
  T : Type u
  [field : Field K]
  [ring : CommRing T]
  [algebra : Algebra K T]
  n : ℕ
  rho : T →ₐ[K] T ⊗[K] AddMonoidAlgebra K (ZMod n)

attribute [instance] Observation.field Observation.ring Observation.algebra

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Observation.{u} Observation.T
    (fun p => p.T ⊗[p.K] AddMonoidAlgebra p.K (ZMod p.n))

def actual : Realization signature.{u} :=
  realize signature (fun _ p x => p.rho x) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law A := ∀ {K T : Type u} [Field K] [CommRing T] [Algebra K T] {n : ℕ}
    (rho : T →ₐ[K] T ⊗[K] AddMonoidAlgebra K (ZMod n)) {x : T},
    x ∈ weightSpace rho 0 ↔
      A.readout () ⟨K, T, n, rho⟩ x = x ⊗ₜ[K] (1 : AddMonoidAlgebra K (ZMod n))

private def test : Observation.{u} where
  K := ULift.{u} ℚ
  T := ULift.{u} ℚ
  n := 1
  rho := Algebra.TensorProduct.includeLeft

private theorem test_tmul_ne_zero :
    (1 : test.T) ⊗ₜ[test.K] (1 : AddMonoidAlgebra test.K (ZMod test.n)) ≠ 0 := by
  intro h
  let project := Algebra.TensorProduct.lift (AlgHom.id test.K test.K)
    (Bialgebra.counitAlgHom test.K (AddMonoidAlgebra test.K (ZMod test.n)))
    (fun _ _ => Commute.all _ _)
  rw [← Algebra.TensorProduct.one_def] at h
  exact one_ne_zero ((map_one project).symm.trans ((congrArg project h).trans (map_zero project)))

private theorem rejectedLaw : ¬ arena.{u}.Law rejected.{u} := by
  intro law
  have h := (law test.rho (x := (1 : test.T))).mp
    ((mem_weightSpace_zero test.rho).mpr rfl)
  exact test_tmul_ne_zero h.symm

private theorem depends : ObservationalDependence signature.{u} actual.{u} := by
  rintro ⟨⟩
  refine ⟨test, 1, 0, ?_⟩
  change test.rho 1 ≠ test.rho 0
  rw [map_zero]
  exact test_tmul_ne_zero

def evidence : Registration arena.{u} (type_of% @mem_weightSpace_zero.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_weightSpace_zero, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_weightSpace_zero.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading.mem_weightSpace_zero |>.str
      "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading
    definition := none
    coordinates := #[0, 1, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading
