import D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import Reg.Support.UniverseSingleReadout
import Batteries.Tactic.OpenPrivate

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

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.SupportEquivalence

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u
noncomputable section

private abbrev Parameters := Σ K : Type u, Σ _ : Field K, Cell

private abbrev matrixSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u}
    (fun p => Matrix Cell Cell p.1) (fun p => Cell → p.1)

private def walshMap : Realization matrixSignature.{u} :=
  realize _ (fun _ p M => M p.2.2) (fun e => nomatch e)

private def eraseWalsh : Realization matrixSignature.{u} :=
  realize _ (fun _ p M _ => M p.2.2 p.2.2) (fun e => nomatch e)

private theorem rationalLift_charZero : CharZero (ULift.{u} ℚ) :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h : (_ : ℚ) = _)⟩

private theorem walsh_depends : ObservationalDependence matrixSignature.{u} walshMap.{u} := by
  rintro ⟨⟩
  let K := ULift.{u} ℚ
  let i : Cell := (0, 0, 0)
  refine ⟨⟨K, inferInstance, i⟩, 0, 1, ?_⟩
  intro eq
  have h := congrFun eq i
  change (0 : K) = (1 : Matrix Cell Cell K) i i at h
  rw [Matrix.one_apply_eq] at h
  exact zero_ne_one h

private abbrev arena : Arena where
  signature := matrixSignature.{u}
  Law R := ∀ (K : Type u) [field : Field K] [CharZero K] (M : Matrix Cell Cell K),
      M ∈ LinearMap.range (affineCoefficients K) ↔
        ∀ i j, ¬ SupportIncluded i j →
          R.readout () ⟨K, field, i⟩ (walshCoordinatesOver K M) j = 0

private theorem erased_fails : ¬ arena.{u}.Law eraseWalsh.{u} := by
  intro law
  let K := ULift.{u} ℚ
  let : CharZero K := rationalLift_charZero
  let i : Cell := (0, 0, 0)
  let j : Cell := (1, 0, 0)
  have hm : (1 : Matrix Cell Cell K) ∈ LinearMap.range (affineCoefficients K) := by
    apply (mem_affineCoefficients_iff_walsh_support K 1).mpr
    intro a b h
    rw [map_one]
    apply Matrix.one_apply_ne
    intro eq
    subst b
    exact h ⟨id, id, id⟩
  have forbidden : ¬ SupportIncluded i j := fun h => (by decide : (1 : Fin 4) ≠ 0) (h.1 rfl)
  have h := (law K 1).mp hm i j forbidden
  change walshCoordinatesOver K 1 i i = 0 at h
  rw [map_one, Matrix.one_apply_eq] at h
  exact one_ne_zero h

def family : Registration arena.{u} (type_of% @mem_affineCoefficients_iff_walsh_support.{u}) where
  actual := walshMap
  bridge := Iff.rfl
  variation := ⟨@mem_affineCoefficients_iff_walsh_support.{u}, eraseWalsh, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law walshMap eraseWalsh erased_fails
  dependence := walsh_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_affineCoefficients_iff_walsh_support.{u}) (Realization matrixSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.mem_affineCoefficients_iff_walsh_support.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.SupportEquivalence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSignature walshMap.readout walshMap.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.SupportEquivalence

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.AdjoinedAlgebraRank

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u
noncomputable section

private abbrev Parameters := Σ K : Type u, Field K

private abbrev Adjoin (p : Parameters.{u}) :=
  letI : Field p.1 := p.2
  Subalgebra p.1 (Matrix Cell Cell p.1)

private abbrev adjoinSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u}
    (fun p => Set (Matrix Cell Cell p.1)) Adjoin

private def adjoinReadout : Realization adjoinSignature.{u} :=
  realize _ (fun _ p S => letI : Field p.1 := p.2; Algebra.adjoin p.1 S) (fun e => nomatch e)

private def emptyAlgebra : Realization adjoinSignature.{u} :=
  realize _ (fun _ p _ => letI : Field p.1 := p.2; (⊥ : Adjoin p)) (fun e => nomatch e)

private theorem rationalLift_charZero : CharZero (ULift.{u} ℚ) :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h : (_ : ℚ) = _)⟩

private theorem adjoin_depends : ObservationalDependence adjoinSignature.{u} adjoinReadout.{u} := by
  rintro ⟨⟩
  let K := ULift.{u} ℚ
  let : CharZero K := rationalLift_charZero
  refine ⟨⟨K, inferInstance⟩, (Algebra.ofId ℚ K).mapMatrix '' forwardGenerators, ∅, ?_⟩
  intro eq
  change Algebra.adjoin K ((Algebra.ofId ℚ K).mapMatrix '' forwardGenerators) =
    Algebra.adjoin K ∅ at eq
  have hc := finrank_affine_algebra K
  rw [eq, Algebra.adjoin_empty, Subalgebra.finrank_bot] at hc
  exact (by decide : (1 : Nat) ≠ 2197) hc

private abbrev arena : Arena where
  signature := adjoinSignature.{u}
  Law R := ∀ (K : Type u) [field : Field K] [CharZero K],
      Module.finrank K (R.readout () ⟨K, field⟩ ((Algebra.ofId ℚ K).mapMatrix '' forwardGenerators)) = 2197

private theorem erased_fails : ¬ arena.{u}.Law emptyAlgebra.{u} := by
  intro law
  let K := ULift.{u} ℚ
  let : CharZero K := rationalLift_charZero
  have h := law K
  change Module.finrank K (⊥ : Subalgebra K (Matrix Cell Cell K)) = 2197 at h
  rw [Subalgebra.finrank_bot] at h
  exact (by decide : (1 : Nat) ≠ 2197) h

def family : Registration arena.{u} (type_of% @finrank_affine_algebra.{u}) where
  actual := adjoinReadout
  bridge := Iff.rfl
  variation := ⟨@finrank_affine_algebra.{u}, emptyAlgebra, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law adjoinReadout emptyAlgebra erased_fails
  dependence := adjoin_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finrank_affine_algebra.{u}) (Realization adjoinSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.finrank_affine_algebra.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.AdjoinedAlgebraRank.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize adjoinSignature adjoinReadout.readout adjoinReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.AdjoinedAlgebraRank

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.CoefficientRank

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u
noncomputable section

private abbrev Parameters := Σ K : Type u, Field K

private abbrev Coefficients (p : Parameters.{u}) :=
  letI : Field p.1 := p.2
  (Cell × Cell → p.1) →ₗ[p.1] Matrix Cell Cell p.1

private abbrev MatrixSubmodule (p : Parameters.{u}) :=
  letI : Field p.1 := p.2
  Submodule p.1 (Matrix Cell Cell p.1)

private abbrev rankSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u} Coefficients MatrixSubmodule

private def rangeReadout : Realization rankSignature.{u} :=
  realize _ (fun _ p L => letI : Field p.1 := p.2; LinearMap.range L) (fun e => nomatch e)

private def emptyRange : Realization rankSignature.{u} :=
  realize _ (fun _ p _ => letI : Field p.1 := p.2; (⊥ : MatrixSubmodule p)) (fun e => nomatch e)

private theorem rationalLift_charZero : CharZero (ULift.{u} ℚ) :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h : (_ : ℚ) = _)⟩

private theorem range_depends : ObservationalDependence rankSignature.{u} rangeReadout.{u} := by
  rintro ⟨⟩
  let K := ULift.{u} ℚ
  let : CharZero K := rationalLift_charZero
  refine ⟨⟨K, inferInstance⟩, affineCoefficients K, 0, ?_⟩
  intro eq
  change LinearMap.range (affineCoefficients K) =
    LinearMap.range (0 : (Cell × Cell → K) →ₗ[K] Matrix Cell Cell K) at eq
  have hc := (affine_image_dimension_kernel K).1
  rw [eq, LinearMap.range_zero, finrank_bot] at hc
  exact (by decide : (0 : Nat) ≠ 2197) hc

private abbrev arena : Arena where
  signature := rankSignature.{u}
  Law R := ∀ (K : Type u) [field : Field K] [CharZero K],
      Module.finrank K (R.readout () ⟨K, field⟩ (affineCoefficients K)) = 2197 ∧
        Module.finrank K (LinearMap.ker (affineCoefficients K)) = 1899

private theorem erased_fails : ¬ arena.{u}.Law emptyRange.{u} := by
  intro law
  let K := ULift.{u} ℚ
  let : CharZero K := rationalLift_charZero
  have h := (law K).1
  change Module.finrank K (⊥ : Submodule K (Matrix Cell Cell K)) = 2197 at h
  rw [finrank_bot] at h
  exact (by decide : (0 : Nat) ≠ 2197) h

def family : Registration arena.{u} (type_of% @affine_image_dimension_kernel.{u}) where
  actual := rangeReadout
  bridge := Iff.rfl
  variation := ⟨@affine_image_dimension_kernel.{u}, emptyRange, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law rangeReadout emptyRange erased_fails
  dependence := range_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_image_dimension_kernel.{u}) (Realization rankSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affine_image_dimension_kernel.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.CoefficientRank.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature rangeReadout.readout rangeReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.CoefficientRank

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.AlgebraRange

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u
noncomputable section



private abbrev arena : Arena where
  signature := AdjoinedAlgebraRank.adjoinSignature.{u}
  Law R := ∀ (K : Type u) [field : Field K] [CharZero K],
      (affineMonoidAlgebraHom K).range =
        R.readout () ⟨K, field⟩ ((Algebra.ofId ℚ K).mapMatrix '' forwardGenerators)

private theorem erased_fails : ¬ arena.{u}.Law AdjoinedAlgebraRank.emptyAlgebra.{u} := by
  intro law
  let K := ULift.{u} ℚ
  let : CharZero K := AdjoinedAlgebraRank.rationalLift_charZero
  have h := law K
  change (affineMonoidAlgebraHom K).range = ⊥ at h
  have hdim := finrank_affine_algebra K
  rw [← affineMonoidAlgebraHom_algebraRange K, h, Subalgebra.finrank_bot] at hdim
  exact (by decide : (1 : Nat) ≠ 2197) hdim

def family : Registration arena.{u} (type_of% @affineMonoidAlgebraHom_algebraRange.{u}) where
  actual := AdjoinedAlgebraRank.adjoinReadout
  bridge := Iff.rfl
  variation := ⟨@affineMonoidAlgebraHom_algebraRange.{u}, AdjoinedAlgebraRank.emptyAlgebra, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law AdjoinedAlgebraRank.adjoinReadout AdjoinedAlgebraRank.emptyAlgebra erased_fails
  dependence := AdjoinedAlgebraRank.adjoin_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affineMonoidAlgebraHom_algebraRange.{u}) (Realization AdjoinedAlgebraRank.adjoinSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affineMonoidAlgebraHom_algebraRange.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.AlgebraRange.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize AdjoinedAlgebraRank.adjoinSignature AdjoinedAlgebraRank.adjoinReadout.readout AdjoinedAlgebraRank.adjoinReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.AlgebraRange

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.CoefficientRankWithClosure

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u
noncomputable section

open private forwardGenerators_mul_mem forwardGenerators_one_mem from D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension

private abbrev arena : Arena where
  signature := CoefficientRank.rankSignature.{u}
  Law R := ∀ (K : Type u) [field : Field K] [CharZero K]
      (_hClosed : ∀ (M N : CellMatrix), M ∈ forwardGenerators → N ∈ forwardGenerators →
        M * N ∈ forwardGenerators) (_hOne : (1 : CellMatrix) ∈ forwardGenerators),
      Module.finrank K (R.readout () ⟨K, field⟩ (affineCoefficients K)) = 2197 ∧
        Module.finrank K (LinearMap.ker (affineCoefficients K)) = 1899

private theorem erased_fails : ¬ arena.{u}.Law CoefficientRank.emptyRange.{u} := by
  intro law
  let K := ULift.{u} ℚ
  let : CharZero K := CoefficientRank.rationalLift_charZero
  have h := (law K forwardGenerators_mul_mem forwardGenerators_one_mem).1
  change Module.finrank K (⊥ : Submodule K (Matrix Cell Cell K)) = 2197 at h
  rw [finrank_bot] at h
  exact (by decide : (0 : Nat) ≠ 2197) h

def family : Registration arena.{u} (type_of% @finrank_affine_coefficients_of_closed.{u}) where
  actual := CoefficientRank.rangeReadout
  bridge := Iff.rfl
  variation := ⟨@finrank_affine_coefficients_of_closed.{u}, CoefficientRank.emptyRange, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law CoefficientRank.rangeReadout CoefficientRank.emptyRange erased_fails
  dependence := CoefficientRank.range_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finrank_affine_coefficients_of_closed.{u}) (Realization CoefficientRank.rankSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.finrank_affine_coefficients_of_closed.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.CoefficientRankWithClosure.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CoefficientRank.rankSignature CoefficientRank.rangeReadout.readout CoefficientRank.rangeReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension.CoefficientRankWithClosure
