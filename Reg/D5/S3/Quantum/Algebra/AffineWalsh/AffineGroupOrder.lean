import D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Batteries.Tactic.OpenPrivate

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

open private ResetWreathSubmonoid ResetWreathInclusion ResetWreathQuotient from
  D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder

noncomputable section

namespace StrictUnitHierarchy

private abbrev scaleSignature : Signature :=
  signature Unit (fun _ => (Fin 3 → Scalarˣ) →* (Fin 3 → (Scalar ≃ᵃ[Scalar] Scalar)))
    (fun _ => (Fin 3 → Scalarˣ) → (Fin 3 → (Scalar ≃ᵃ[Scalar] Scalar)))

private def scaleAction : Realization scaleSignature :=
  realize scaleSignature (fun _ _ f => ⇑f) (fun e => nomatch e)

private def noScaleAction : Realization scaleSignature :=
  realize scaleSignature (fun _ _ _ _ => 1) (fun e => nomatch e)

private def omegaUnit : Scalarˣ :=
  Units.mk0 (fieldDigit 2) (fun eq =>
    (by decide : (2 : Fin 4) ≠ 0) (fieldDigit.injective eq))

private theorem distinct_scales : (1 : Fin 3 → Scalarˣ) ≠ fun _ => omegaUnit := by
  intro eq
  have h := congrArg (fun f : Fin 3 → Scalarˣ => (f 0).val) eq
  change fieldDigit 1 = fieldDigit 2 at h
  exact (by decide : (1 : Fin 4) ≠ 2) (fieldDigit.injective h)

private theorem scale_depends : ObservationalDependence scaleSignature scaleAction := by
  rintro ⟨⟩
  refine ⟨(), pureUnitsIntoScalars, 1, ?_⟩
  intro eq
  have h := congrFun eq (fun _ => omegaUnit)
  have h₀ := congrFun eq (1 : Fin 3 → Scalarˣ)
  exact distinct_scales (strict_affine_unit_hierarchy.1.1 (h₀.trans h.symm))

private abbrev arena : Arena where
  signature := scaleSignature
  Law R := (Function.Injective (R.readout () () pureUnitsIntoScalars) ∧ ¬ Function.Surjective pureUnitsIntoScalars) ∧
    (Function.Injective scalarsIntoBinaryAxes ∧ ¬ Function.Surjective scalarsIntoBinaryAxes) ∧
    (Function.Injective axisUnitsIntoSix ∧ ¬ Function.Surjective axisUnitsIntoSix)

private theorem erased_fails : ¬ arena.Law noScaleAction := by
  intro h
  exact distinct_scales (h.1.1 (a₁ := 1) (a₂ := fun _ => omegaUnit) rfl)

def family : Registration arena (type_of% @strict_affine_unit_hierarchy) where
  actual := scaleAction
  bridge := Iff.rfl
  variation := ⟨@strict_affine_unit_hierarchy, noScaleAction, erased_fails⟩
  sensitivity := sensitivity arena.Law scaleAction noScaleAction erased_fails
  dependence := scale_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@strict_affine_unit_hierarchy) (Realization scaleSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.strict_affine_unit_hierarchy.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder.StrictUnitHierarchy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scaleSignature scaleAction.readout scaleAction.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end StrictUnitHierarchy

namespace ScalarOrder

universe u_1

private abbrev scalarCardSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Type u_1) (fun _ => Nat)

private def actual : Realization scalarCardSignature.{u_1} :=
  realize _ (fun _ _ K => Nat.card K) (fun e => nomatch e)

private def erased : Realization scalarCardSignature.{u_1} :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := scalarCardSignature.{u_1}
  Law O := ∀ (K : Type u_1) [Field K] [Finite K],
    Nat.card (K ≃ᵃ[K] K) = (Nat.card K - 1) * O.readout () () K

private theorem liftCard (n : Nat) [NeZero n] : Nat.card (ULift.{u_1} (ZMod n)) = n := by
  rw [Nat.card_ulift, Nat.card_eq_fintype_card, ZMod.card]

private theorem erased_fails : ¬ arena.{u_1}.Law erased := by
  intro h
  let K := ULift.{u_1} (ZMod 2)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : Nat.card K = 2 := liftCard 2
  have lost : Nat.card (K ≃ᵃ[K] K) = 0 := by
    have raw := h K
    change Nat.card (K ≃ᵃ[K] K) = (Nat.card K - 1) * 0 at raw
    simpa only [Nat.mul_zero] using raw
  rw [scalarAffineOrder K, hc] at lost
  exact (by decide : (2 - 1) * 2 ≠ (0 : Nat)) lost

private theorem depends : ObservationalDependence scalarCardSignature.{u_1} actual := by
  intro _
  refine ⟨(), ULift.{u_1} (ZMod 2), ULift.{u_1} (ZMod 3), ?_⟩
  change Nat.card (ULift.{u_1} (ZMod 2)) ≠ Nat.card (ULift.{u_1} (ZMod 3))
  rw [liftCard, liftCard]
  decide

def family : Registration arena.{u_1} (type_of% @scalarAffineOrder.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalarAffineOrder.{u_1}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scalarAffineOrder.{u_1}) (Realization scalarCardSignature.{u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.scalarAffineOrder.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder.ScalarOrder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarCardSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ScalarOrder

private abbrev dimensionSignature : Signature := signature Unit (fun _ => Nat) (fun _ => Nat)

private def zeroCount : Realization dimensionSignature :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev Coordinates (n : Nat) := Fin n → ZMod 2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace BinaryUnits

private def actual : Realization dimensionSignature :=
  realize _ (fun _ _ n => Nat.card (Coordinates n ≃ᵃ[ZMod 2] Coordinates n)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := dimensionSignature
  Law O := ∀ n : Nat,
    O.readout () () n = Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) * 2^n

private theorem glZero : Nat.card (Matrix.GeneralLinearGroup (Fin 0) (ZMod 2)) = 1 :=
  Nat.card_unique

private theorem glOne : Nat.card (Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)) = 1 := by
  rw [Matrix.card_GL_field, ZMod.card]
  simp

private theorem erased_fails : ¬ arena.Law zeroCount := by
  intro h
  have lost := h 0
  change 0 = Nat.card (Matrix.GeneralLinearGroup (Fin 0) (ZMod 2)) * 2^0 at lost
  rw [glZero] at lost
  exact (by decide : (0 : Nat) ≠ 1 * 2^0) lost

private theorem depends : ObservationalDependence dimensionSignature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change Nat.card (Coordinates 0 ≃ᵃ[ZMod 2] Coordinates 0) ≠
    Nat.card (Coordinates 1 ≃ᵃ[ZMod 2] Coordinates 1)
  rw [binaryAffineOrder, binaryAffineOrder, glZero, glOne]
  decide

def family : Registration arena (type_of% binaryAffineOrder) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨binaryAffineOrder, zeroCount, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    binaryAffineOrder (Realization dimensionSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.binaryAffineOrder.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder.BinaryUnits.family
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
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BinaryUnits

namespace PowerObstruction

universe u

private abbrev MonoidParams := Σ M : Type u, Monoid M

private abbrev powerSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature MonoidParams.{u}
    (fun p => p.1) (fun p => ℕ → p.1)

private def actual : Realization powerSignature.{u} :=
  realize _ (fun _ p x k => letI : Monoid p.1 := p.2; x ^ k) (fun e => nomatch e)

private def shifted : Realization powerSignature.{u} :=
  realize _ (fun _ p x k => letI : Monoid p.1 := p.2; x ^ (k + 1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := powerSignature.{u}
  Law R := ∀ {M : Type u} [m : Monoid M],
    (∀ x : M, ∃ k : ℕ, R.readout () ⟨M, m⟩ x k = x ^ (k + 1)) →
    ∀ (S : Submonoid M) (q : S →* FiniteAffine.Affine), ¬ Function.Surjective q

private theorem shifted_fails : ¬ arena.{u}.Law shifted := by
  intro h
  let M := ULift.{u} FiniteAffine.Affine
  let S : Submonoid M := ⊤
  let q : S →* FiniteAffine.Affine :=
    { toFun := fun s => s.val.down
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact @h M inferInstance (fun _ => ⟨0, rfl⟩) S q
    (fun v => ⟨⟨⟨v⟩, Submonoid.mem_top _⟩, rfl⟩)

private theorem actual_dependence : ObservationalDependence powerSignature.{u} actual := by
  rintro ⟨⟩
  let M := ULift.{u} FiniteAffine.Affine
  refine ⟨⟨M, inferInstance⟩, ⟨FiniteAffine.constant (0,0,0)⟩, 1, ?_⟩
  intro h
  have hx := congrArg ULift.down (congrFun h 1)
  change FiniteAffine.constant (0,0,0) ^ (1 : ℕ) = (1 : FiniteAffine.Affine) ^ (1 : ℕ) at hx
  exact (by decide +kernel : FiniteAffine.constant (0,0,0) ≠ 1) (by simpa using hx)

def family : Registration arena (type_of% @chapterAffine_not_aperiodic_divisor.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chapterAffine_not_aperiodic_divisor.{u}, shifted, shifted_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual shifted shifted_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chapterAffine_not_aperiodic_divisor.{u}) (Realization powerSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.chapterAffine_not_aperiodic_divisor.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder.PowerObstruction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize powerSignature.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "domain", "body", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end PowerObstruction
namespace ChapterDivisor


private abbrev divisionSignature : Signature :=
  signature ResetWreathSubmonoid (fun S => ResetWreathQuotient S)
    (fun S => ResetWreathQuotient S)

private def quotientFunction : Realization divisionSignature :=
  realize divisionSignature (fun _ _ q => q) (fun e => nomatch e)

private def constantQuotient : Realization divisionSignature :=
  realize divisionSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem nonidentity : FiniteAffine.constant (0,0,0) ≠ (1 : FiniteAffine.Affine) := by
  decide +kernel

private theorem quotient_depends : ObservationalDependence divisionSignature quotientFunction := by
  rintro ⟨⟩
  obtain ⟨S, _, q, hq⟩ := chapterAffine_divides_regularResetWreath
  refine ⟨S, q, 1, ?_⟩
  intro eq
  obtain ⟨x, hx⟩ := hq (FiniteAffine.constant (0,0,0))
  exact nonidentity (hx.symm.trans (congrArg (fun r : ResetWreathQuotient S => r x) eq))

private abbrev arena : Arena where
  signature := divisionSignature
  Law R := ∃ (S : ResetWreathSubmonoid),
      (∃ j : ResetWreathInclusion S,
        Function.Injective j) ∧
      (∃ q : ResetWreathQuotient S, Function.Surjective (R.readout () S q))

private theorem erased_fails : ¬ arena.Law constantQuotient := by
  intro h
  obtain ⟨S, _, q, hq⟩ := h
  obtain ⟨x, hx⟩ := hq (FiniteAffine.constant (0,0,0))
  exact nonidentity hx.symm

def family : Registration arena (type_of% @chapterAffine_divides_regularResetWreath) where
  actual := quotientFunction
  bridge := Iff.rfl
  variation := ⟨@chapterAffine_divides_regularResetWreath, constantQuotient, erased_fails⟩
  sensitivity := sensitivity arena.Law quotientFunction constantQuotient erased_fails
  dependence := quotient_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chapterAffine_divides_regularResetWreath) (Realization divisionSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.chapterAffine_divides_regularResetWreath.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder.ChapterDivisor.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize divisionSignature quotientFunction.readout quotientFunction.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end ChapterDivisor

end

namespace AffineEvaluation

open private axes affineCoordinates from D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder

private abbrev axisSignature : Signature :=
  signature FiniteAffine.Affine (fun _ => Cell) (fun _ => Fin 3 → Fin 4)

private def actual : Realization axisSignature :=
  realize axisSignature (fun _ f x => axes (FiniteAffine.eval f x)) (fun e => nomatch e)

private def erased : Realization axisSignature :=
  realize axisSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := axisSignature
  Law R := ∀ (f : FiniteAffine.Affine) (x : Cell) (i : Fin 3),
    affineCoordinates f i (fieldDigit (axes x i)) = fieldDigit (R.readout () f x i)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have eq := (h FiniteAffine.identity (1, 0, 0) 0).symm.trans
    (affineCoordinates_eval FiniteAffine.identity (1, 0, 0) 0)
  rw [FiniteAffine.eval_identity] at eq
  exact Fin.zero_ne_one (fieldDigit.injective (show fieldDigit 0 = fieldDigit 1 from eq))

private theorem actual_dependence : ObservationalDependence axisSignature actual := by
  rintro ⟨⟩
  refine ⟨FiniteAffine.identity, (0, 0, 0), (1, 0, 0), ?_⟩
  intro eq
  change axes (FiniteAffine.eval FiniteAffine.identity (0, 0, 0)) =
    axes (FiniteAffine.eval FiniteAffine.identity (1, 0, 0)) at eq
  simp only [FiniteAffine.eval_identity] at eq
  exact Fin.zero_ne_one (congrFun eq 0)

def family : Registration arena (type_of% @affineCoordinates_eval) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affineCoordinates_eval, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affineCoordinates_eval) (Realization axisSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affineCoordinates_eval.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder.AffineEvaluation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize axisSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end AffineEvaluation

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder
