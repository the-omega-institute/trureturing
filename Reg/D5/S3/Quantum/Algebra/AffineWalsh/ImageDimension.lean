import D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
  (Cell forwardAffine affineMonoidAlgebraHom affineMonoidAlgebraHom_dimensions)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine (Affine constant)
open LeanInformationAudit

set_option autoImplicit false

universe u

noncomputable section

private abbrev Params := Σ K : Type u, Field K

private abbrev SourceHom (p : Params.{u}) :=
  letI : Field p.1 := p.2
  MonoidAlgebra p.1 Affine →ₐ[p.1] Matrix Cell Cell p.1

private abbrev LinearObservation (p : Params.{u}) :=
  letI : Field p.1 := p.2
  @LinearMap p.1 p.1 _ _ (RingHom.id p.1) (MonoidAlgebra p.1 Affine) (Matrix Cell Cell p.1)
    (Semiring.toAddCommMonoid) (Semiring.toAddCommMonoid) Algebra.toModule Algebra.toModule

private abbrev dimensionSignature : Signature.{u+1, u, 0, u, 0} where
  Params := Params.{u}
  State := SourceHom
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := LinearObservation
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization dimensionSignature.{u} :=
  realize dimensionSignature (fun _ p h =>
    letI : Field p.1 := p.2
    h.toLinearMap) (fun e => nomatch e)

private def erased : Realization dimensionSignature.{u} :=
  realize dimensionSignature (fun _ p _ =>
    letI : Field p.1 := p.2
    (0 : LinearObservation p)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := dimensionSignature.{u}
  Law O := ∀ (K : Type u) [F : Field K] [CharZero K],
    Module.finrank K (LinearMap.range (O.readout () ⟨K, F⟩ (affineMonoidAlgebraHom K))) = 2197 ∧
    Module.finrank K (LinearMap.ker (O.readout () ⟨K, F⟩ (affineMonoidAlgebraHom K))) = 1899

private theorem rationalLift_charZero : CharZero (ULift.{u} ℚ) :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h : (_ : ℚ) = _)⟩

private theorem erased_rejected : ¬ arena.{u}.Law erased := by
  intro law
  let K := ULift.{u} ℚ
  let : CharZero K := rationalLift_charZero
  have hr := (law K).1
  change Module.finrank K (LinearMap.range (0 : MonoidAlgebra K Affine →ₗ[K] Matrix Cell Cell K)) =
    2197 at hr
  rw [LinearMap.range_zero, finrank_bot] at hr
  exact (by decide : (0 : ℕ) ≠ 2197) hr

private def trivial (K : Type u) [Field K] : MonoidAlgebra K Affine →ₐ[K] Matrix Cell Cell K :=
  MonoidAlgebra.lift K _ _
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := fun _ _ => (mul_one 1).symm }

private theorem actual_dependence : ObservationalDependence dimensionSignature.{u} actual := by
  intro i
  cases i
  let K := ULift.{u} ℚ
  let : CharZero K := rationalLift_charZero
  refine ⟨⟨K, inferInstance⟩, affineMonoidAlgebraHom K, trivial K, ?_⟩
  change (affineMonoidAlgebraHom K).toLinearMap ≠ (trivial K).toLinearMap
  intro same
  let z : Cell := (0, 0, 0)
  let v : Cell := (1, 0, 0)
  let f := constant z
  have h := congrArg (fun L : MonoidAlgebra K Affine →ₗ[K] Matrix Cell Cell K =>
    L (MonoidAlgebra.of K Affine f) z v) same
  change (affineMonoidAlgebraHom K (MonoidAlgebra.of K Affine f)) z v =
    (trivial K (MonoidAlgebra.of K Affine f)) z v at h
  rw [affineMonoidAlgebraHom, trivial, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of] at h
  change ((Algebra.ofId ℚ K) (forwardAffine f.scale f.shift z v)) = (1 : Matrix Cell Cell K) z v at h
  have hl : forwardAffine f.scale f.shift z v = 1 := by decide +kernel
  have hr : (1 : Matrix Cell Cell K) z v = 0 := Matrix.one_apply_ne (by decide +kernel)
  rw [hl, map_one, hr] at h
  exact one_ne_zero h

def family : Registration arena.{u} (type_of% @affineMonoidAlgebraHom_dimensions.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affineMonoidAlgebraHom_dimensions.{u}, erased, erased_rejected⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨erased, ?_, rfl, erased_rejected⟩
      intro other different
      exact (different (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affineMonoidAlgebraHom_dimensions.{u}) (Realization dimensionSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affineMonoidAlgebraHom_dimensions.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimensionSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
    definition := none
    coordinates := #[0]
    -- Range and kernel use the same linearization. Intervene before either.
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
