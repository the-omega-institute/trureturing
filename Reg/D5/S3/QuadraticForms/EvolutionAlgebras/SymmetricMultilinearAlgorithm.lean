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

abbrev signature : Signature :=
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

abbrev throughFieldSize : Arena where
  signature := signature.{u, v, w}
  Law R := ∀ {K : Type u} {V : Type v} {W : Type w} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] {m : ℕ} [Fintype K]
    (μ : Product K V W m), IsSymmetric μ → m ≤ Fintype.card K →
    HasAlgorithm (R.readout () ⟨K, V, W, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, m⟩ μ)

abbrev infiniteField : Arena where
  signature := signature.{u, v, w}
  Law R := ∀ {K : Type u} {V : Type v} {W : Type w} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] {m : ℕ} [Infinite K]
    (μ : Product K V W m), IsSymmetric μ →
    HasAlgorithm (R.readout () ⟨K, V, W, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, m⟩ μ)

private abbrev Scalars (F : Type) := ULift.{u} F
private abbrev Plane (F : Type) := ULift.{v} (Fin 2 → F)
private abbrev Target (F : Type) := ULift.{w} F

section Witness

variable (F : Type) [Field F]

private instance : FiniteDimensional (Scalars.{u} F) (Plane.{v} F) := by
  let _ : Module.Finite F (Plane.{v} F) := Module.Finite.equiv ULift.moduleEquiv.symm
  exact Module.Finite.of_restrictScalars_finite F (Scalars.{u} F) (Plane.{v} F)

private def firstCoord : (Plane.{v} F) →ₗ[Scalars.{u} F] (Scalars.{u} F) where
  toFun x := ⟨x.down 0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def secondCoord : (Plane.{v} F) →ₗ[Scalars.{u} F] (Scalars.{u} F) where
  toFun x := ⟨x.down 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def nonsymmetric : Product (Scalars.{u} F) (Plane.{v} F) (Target.{w} F) 2 :=
  (MultilinearMap.mkPiRing (Scalars.{u} F) (Fin 2) (1 : Target.{w} F)).compLinearMap
    (fun i : Fin 2 => if i = 0 then firstCoord.{u, v} F else secondCoord.{u, v} F)

private theorem nonsymmetric_fails : ¬ HasAlgorithm (nonsymmetric.{u, v, w} F) := by
  rintro ⟨r, forms, weights, h⟩
  let x : Fin 2 → (Plane.{v} F) := fun i => ⟨Pi.single i 1⟩
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have permuted : nonsymmetric.{u, v, w} F (x ∘ σ) = nonsymmetric.{u, v, w} F x := by
    rw [h, h]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (∏ k, forms j ((x ∘ σ) k)) = ∏ k, forms j (x k) from
      Equiv.prod_comp σ (fun k => forms j (x k))]
  have left : nonsymmetric.{u, v, w} F (x ∘ σ) = 0 := by
    simp [nonsymmetric, Fin.prod_univ_two, x, σ, firstCoord, secondCoord]
  have right : nonsymmetric.{u, v, w} F x = 1 := by
    simp [nonsymmetric, Fin.prod_univ_two, x, firstCoord, secondCoord]
  rw [left, right] at permuted
  exact zero_ne_one permuted

private abbrev witnessParameter : Parameters.{u, v, w} :=
  ⟨Scalars.{u} F, Plane.{v} F, Target.{w} F, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 2⟩

/-- Change only the algorithm's input map, holding the symmetry and exchange data fixed. -/
noncomputable def rejected : Realization signature.{u, v, w} := by
  classical
  exact realize signature
    (fun _ p μ => if h : witnessParameter F = p then h ▸ nonsymmetric.{u, v, w} F else μ)
    (fun e => nomatch e)

private abbrev zeroProduct : Product (Scalars.{u} F) (Plane.{v} F) (Target.{w} F) 2 := 0

private theorem rejected_at_witness :
    ¬ HasAlgorithm ((rejected.{u, v, w} F).readout () (witnessParameter F) (zeroProduct F)) := by
  intro h
  apply nonsymmetric_fails F
  simpa [rejected, realize] using h

end Witness

private theorem rejected_finiteCriterion :
    ¬ finiteCriterion.{u, v, w}.Law (rejected (ZMod 2)) := by
  intro law
  have check := law (zeroProduct.{u, v, w} (ZMod 2)) (fun _ _ => by simp)
  have hex : FrobeniusExchange (Fintype.card (Scalars.{u} (ZMod 2)))
      (zeroProduct.{u, v, w} (ZMod 2)) := by
    intro r e x y z
    simp
  exact rejected_at_witness (ZMod 2) (check.mpr hex)

private theorem rejected_throughFieldSize :
    ¬ throughFieldSize.{u, v, w}.Law (rejected (ZMod 2)) := by
  intro law
  have hbound : 2 ≤ Fintype.card (Scalars.{u} (ZMod 2)) := by
    rw [Fintype.card_ulift, ZMod.card]
  exact rejected_at_witness (ZMod 2)
    (law (zeroProduct.{u, v, w} (ZMod 2)) (fun _ _ => by simp) hbound)

private theorem rejected_infiniteField :
    ¬ infiniteField.{u, v, w}.Law (rejected ℚ) := by
  intro law
  exact rejected_at_witness ℚ (law (zeroProduct.{u, v, w} ℚ) (fun _ _ => by simp))

private theorem dependence : ObservationalDependence signature.{u, v, w} actual := by
  intro i
  refine ⟨witnessParameter (ZMod 2), nonsymmetric.{u, v, w} (ZMod 2),
    zeroProduct (ZMod 2), ?_⟩
  intro h
  change nonsymmetric.{u, v, w} (ZMod 2) = 0 at h
  apply nonsymmetric_fails (ZMod 2)
  rw [h]
  exact ⟨0, Fin.elim0, Fin.elim0, fun x => by simp⟩

noncomputable def finiteCriterionSource :
    Registration finiteCriterion.{u, v, w} (type_of% @hasAlgorithm_iff_frobenius_exchange.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨hasAlgorithm_iff_frobenius_exchange, rejected (ZMod 2), rejected_finiteCriterion⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity finiteCriterion.{u, v, w}.Law
    actual (rejected (ZMod 2)) rejected_finiteCriterion
  dependence := dependence

noncomputable def finiteCriterionRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@hasAlgorithm_iff_frobenius_exchange.{u, v, w}) (Realization signature.{u, v, w}) Unit Unit := {
  unitName :=
    `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.SymmetricMultilinearAlgorithm.finiteCriterionUnit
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


noncomputable def throughFieldSizeSource :
    Registration throughFieldSize.{u, v, w} (type_of% @hasAlgorithm_of_le_card.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨hasAlgorithm_of_le_card, rejected (ZMod 2), rejected_throughFieldSize⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity throughFieldSize.{u, v, w}.Law
    actual (rejected (ZMod 2)) rejected_throughFieldSize
  dependence := dependence

noncomputable def throughFieldSizeRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@hasAlgorithm_of_le_card.{u, v, w}) (Realization signature.{u, v, w}) Unit Unit := {
  unitName :=
    `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.SymmetricMultilinearAlgorithm.throughFieldSizeUnit
  realizationName := ``throughFieldSizeSource
  realizationSource := none
  generated := false
  arena := .source ⟨throughFieldSize.{u, v, w}⟩
  objectArena := .source ⟨throughFieldSize.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source throughFieldSize.{u, v, w} ⟨throughFieldSizeSource.{u, v, w}⟩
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
        "body", "body", "body", "body", "body", "body", "arg"]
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


noncomputable def infiniteFieldSource :
    Registration infiniteField.{u, v, w} (type_of% @hasAlgorithm_of_infinite.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨hasAlgorithm_of_infinite, rejected ℚ, rejected_infiniteField⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity infiniteField.{u, v, w}.Law
    actual (rejected ℚ) rejected_infiniteField
  dependence := dependence

noncomputable def infiniteFieldRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@hasAlgorithm_of_infinite.{u, v, w}) (Realization signature.{u, v, w}) Unit Unit := {
  unitName :=
    `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.SymmetricMultilinearAlgorithm.infiniteFieldUnit
  realizationName := ``infiniteFieldSource
  realizationSource := none
  generated := false
  arena := .source ⟨infiniteField.{u, v, w}⟩
  objectArena := .source ⟨infiniteField.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source infiniteField.{u, v, w} ⟨infiniteFieldSource.{u, v, w}⟩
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
        "body", "body", "body", "body", "body", "arg"]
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
