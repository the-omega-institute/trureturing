import D5.S3.QuadraticForms.EvolutionAlgebras.SymmetricMultilinearAlgorithm
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift
import Mathlib.FieldTheory.Finite.Basic
import Reg.Support.UniverseSingleReadout

/-! Source-bound audit of the algorithm occurrence in the evaluation-span criteria. -/

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.SymmetricMultilinearAlgorithm

open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.SymmetricMultilinearAlgorithm
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v w

/-- The parameter fibers retain all carriers, vector-space structures, and arities. -/
abbrev Parameters :=
  Σ (K : Type u) (V : Type v) (W : Type w) (field : Field K) (groupV : AddCommGroup V)
    (_ : @Module K V field.toSemifield.toCommSemiring.toSemiring groupV.toAddCommMonoid)
    (groupW : AddCommGroup W)
    (_ : @Module K W field.toSemifield.toCommSemiring.toSemiring groupW.toAddCommMonoid), ℕ

abbrev state (p : Parameters.{u, v, w}) : Type (max v w) :=
  @Product p.1 p.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
    p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2

abbrev signature.{u, v, w} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u, v, w} state state

def actual : Realization signature.{u, v, w} :=
  realize signature (fun _ _ μ => μ) (fun e => nomatch e)

abbrev finiteCriterion : Arena where
  signature := signature.{u, v, w}
  Law R := ∀ {K : Type u} {V : Type v} {W : Type w} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] {m : ℕ} [Fintype K]
    (μ : Product K V W m), IsSymmetric μ →
    (HasAlgorithm (R.readout () ⟨K, V, W, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, m⟩ μ) ↔ FrobeniusExchange (Fintype.card K) μ)

private abbrev Scalars := ULift.{u} (ZMod 2)
private abbrev Plane := ULift.{v} (Fin 2 → ZMod 2)
private abbrev Target := ULift.{w} (ZMod 2)

private instance : FiniteDimensional Scalars.{u} Plane.{v} :=
  Module.Finite.of_finite

private def firstCoord : Plane.{v} →ₗ[Scalars.{u}] Scalars.{u} where
  toFun x := ⟨x.down 0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def secondCoord : Plane.{v} →ₗ[Scalars.{u}] Scalars.{u} where
  toFun x := ⟨x.down 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def nonsymmetric : Product Scalars.{u} Plane.{v} Target.{w} 2 :=
  (MultilinearMap.mkPiRing Scalars (Fin 2) (1 : Target)).compLinearMap
    (fun i => if i = 0 then firstCoord else secondCoord)

private theorem nonsymmetric_fails : ¬ HasAlgorithm nonsymmetric.{u, v, w} := by
  rintro ⟨r, forms, weights, h⟩
  let x : Fin 2 → Plane.{v} := fun i => ⟨Pi.single i 1⟩
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have permuted : nonsymmetric.{u, v, w} (x ∘ σ) = nonsymmetric.{u, v, w} x := by
    rw [h, h]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (∏ k, forms j ((x ∘ σ) k)) = ∏ k, forms j (x k) from
      Equiv.prod_comp σ (fun k => forms j (x k))]
  have left : nonsymmetric.{u, v, w} (x ∘ σ) = 0 := by
    simp [nonsymmetric, Fin.prod_univ_two, x, σ, firstCoord, secondCoord, Pi.single_apply]
  have right : nonsymmetric.{u, v, w} x = 1 := by
    simp [nonsymmetric, Fin.prod_univ_two, x, firstCoord, secondCoord, Pi.single_apply]
  rw [left, right] at permuted
  exact zero_ne_one permuted

private abbrev witnessParameter : Parameters.{u, v, w} :=
  ⟨Scalars.{u}, Plane.{v}, Target.{w}, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 2⟩

/-- Change only the algorithm's input map, holding the symmetry and exchange data fixed. -/
noncomputable def rejected : Realization signature.{u, v, w} := by
  classical
  exact realize signature
    (fun _ p μ => if h : witnessParameter = p then h ▸ nonsymmetric.{u, v, w} else μ)
    (fun e => nomatch e)

private theorem rejected_finiteCriterion : ¬ finiteCriterion.{u, v, w}.Law rejected := by
  intro law
  have check := @law Scalars.{u} Plane.{v} Target.{w} _ _ _ _ _ _ 2 _
    (0 : Product Scalars.{u} Plane.{v} Target.{w} 2) (fun _ _ => by simp)
  have hex : FrobeniusExchange (Fintype.card Scalars.{u})
      (0 : Product Scalars.{u} Plane.{v} Target.{w} 2) := by
    intro r e x y z
    simp
  have halg := check.mpr hex
  change HasAlgorithm (rejected.readout () witnessParameter 0) at halg
  apply nonsymmetric_fails
  simpa [rejected, realize] using halg

private theorem dependence : ObservationalDependence signature.{u, v, w} actual := by
  intro i
  refine ⟨witnessParameter, nonsymmetric.{u, v, w}, 0, ?_⟩
  intro h
  change nonsymmetric.{u, v, w} = 0 at h
  apply nonsymmetric_fails
  rw [h]
  exact ⟨0, Fin.elim0, Fin.elim0, fun x => by simp⟩

noncomputable def finiteCriterionSource :
    Registration finiteCriterion.{u, v, w} (type_of% @hasAlgorithm_iff_frobenius_exchange.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨hasAlgorithm_iff_frobenius_exchange, rejected, rejected_finiteCriterion⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity finiteCriterion.{u, v, w}.Law
    actual rejected rejected_finiteCriterion
  dependence := dependence

noncomputable def finiteCriterionRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@hasAlgorithm_iff_frobenius_exchange.{u, v, w}) (Realization signature.{u, v, w}) Unit Unit := {
  unitName := ``hasAlgorithm_iff_frobenius_exchange
  realizationName := ``finiteCriterionSource
  realizationSource := none
  generated := false
  arena := .source ⟨finiteCriterion.{u, v, w}⟩
  objectArena := .source ⟨finiteCriterion.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source finiteCriterion.{u, v, w} ⟨finiteCriterionSource.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, v, w} (fun _ _ μ => μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.SymmetricMultilinearAlgorithm
    definition := none
    coordinates := #[0, 1, 2, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }] }

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.SymmetricMultilinearAlgorithm
