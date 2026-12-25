import D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod

/-! Source-bound observations for scalar affine reset and wreath constructions. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AffineReset
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section
universe u_1

private abbrev FieldParams := Σ K : Type u_1, Field K

private abbrev ProbeField := ULift.{u_1} (ZMod 2)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩


namespace Idempotent

private abbrev wreathSignature : Signature :=
  signature FieldParams.{u_1}
    (fun p => letI : Field p.1 := p.2; regularResetWreath (K := p.1))
    (fun p => letI : Field p.1 := p.2; p.1 ≃ᵃ[p.1] p.1)

private def actual : Realization wreathSignature.{u_1} :=
  realize _ (fun _ p f => letI : Field p.1 := p.2; (f.val (0, 1)).2) (fun e => nomatch e)

private def erased : Realization wreathSignature.{u_1} :=
  realize _ (fun _ p _ => letI : Field p.1 := p.2; 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := wreathSignature.{u_1}
  Law O := ∀ {K : Type u_1} [fK : Field K] (f : regularResetWreath (K := K)),
    f * f = f ↔ O.readout () ⟨K, fK⟩ f = 1

private def translation : ProbeField.{u_1} ≃ᵃ[ProbeField.{u_1}] ProbeField.{u_1} :=
  AffineEquiv.constVAdd _ _ 1

private def translated : regularResetWreath (K := ProbeField.{u_1}) :=
  ⟨fun x => (x.1, translation * x.2), ⟨⟨fun _ => 1, translation⟩, rfl⟩⟩

private theorem translation_ne_one : (translation : ProbeField.{u_1} ≃ᵃ[_] _) ≠ 1 := by
  intro h
  have hz := congrArg (fun f : ProbeField.{u_1} ≃ᵃ[_] _ => f 0) h
  simp [translation] at hz

private theorem actual_dependence : ObservationalDependence wreathSignature.{u_1} actual := by
  intro _
  refine ⟨⟨ProbeField.{u_1}, inferInstance⟩, translated, 1, ?_⟩
  change translation * 1 ≠ 1
  simpa using translation_ne_one

private theorem erased_fails : ¬ arena.{u_1}.Law erased := by
  intro h
  have idem := (h translated).mpr rfl
  have same := (regularResetWreath_idempotent_iff (K := ProbeField.{u_1}) translated).mp idem
  change translation * 1 = 1 at same
  exact translation_ne_one (by simpa using same)

def family : Registration arena.{u_1} (type_of% @regularResetWreath_idempotent_iff.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@regularResetWreath_idempotent_iff.{u_1}, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@regularResetWreath_idempotent_iff.{u_1}) (Realization wreathSignature.{u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AffineReset.regularResetWreath_idempotent_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision.Idempotent.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wreathSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Idempotent

namespace Division

private abbrev DivisionParams :=
  Σ K : Type u_1, Σ _ : Field K, Submonoid (Function.End (K × (K ≃ᵃ[K] K)))

private abbrev quotientSignature : Signature :=
  signature DivisionParams.{u_1}
    (fun p => letI : Field p.1 := p.2.1; p.2.2 →* (p.1 →ᵃ[p.1] p.1))
    (fun p => letI : Field p.1 := p.2.1; p.2.2 → (p.1 →ᵃ[p.1] p.1))

private def actual : Realization quotientSignature.{u_1} :=
  realize _ (fun _ p q => letI : Field p.1 := p.2.1; ⇑q) (fun e => nomatch e)

private def erased : Realization quotientSignature.{u_1} :=
  realize _ (fun _ p _ _ => letI : Field p.1 := p.2.1; 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := quotientSignature.{u_1}
  Law O := ∀ {K : Type u_1} [fK : Field K],
    ∃ S : Submonoid (Function.End (K × (K ≃ᵃ[K] K))),
      (∃ j : S →* regularResetWreath (K := K), Function.Injective j) ∧
      (∃ q : S →* (K →ᵃ[K] K), Function.Surjective (O.readout () ⟨K, fK, S⟩ q))

private theorem zero_constant_ne_identity (K : Type u_1) [Field K] :
    AffineMap.const K K 0 ≠ (1 : K →ᵃ[K] K) := by
  intro h
  exact (zero_ne_one : (0 : K) ≠ 1) (congrArg (fun f : K →ᵃ[K] K => f 1) h)

private theorem erased_fails : ¬ arena.{u_1}.Law erased := by
  intro h
  obtain ⟨S, _, q, hq⟩ := @h ProbeField.{u_1} inferInstance
  obtain ⟨_, hf⟩ := hq (AffineMap.const ProbeField.{u_1} ProbeField.{u_1} 0)
  exact zero_constant_ne_identity _ hf.symm

private theorem actual_dependence : ObservationalDependence quotientSignature.{u_1} actual := by
  intro _
  obtain ⟨S, _, q, hq⟩ := scalarAffine_divides_regularResetWreath (K := ProbeField.{u_1})
  refine ⟨⟨ProbeField.{u_1}, inferInstance, S⟩, q, 1, ?_⟩
  intro h
  obtain ⟨x, hx⟩ := hq (AffineMap.const ProbeField.{u_1} ProbeField.{u_1} 0)
  exact zero_constant_ne_identity _ (hx.symm.trans (congrFun h x))

def family : Registration arena.{u_1} (type_of% @scalarAffine_divides_regularResetWreath.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalarAffine_divides_regularResetWreath.{u_1}, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scalarAffine_divides_regularResetWreath.{u_1}) (Realization quotientSignature.{u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AffineReset.scalarAffine_divides_regularResetWreath.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision.Division.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quotientSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Division

namespace ResetCard

private abbrev resetSignature : Signature :=
  signature FieldParams.{u_1}
    (fun p => letI : Field p.1 := p.2; Submonoid (p.1 →ᵃ[p.1] p.1))
    (fun p => letI : Field p.1 := p.2; (p.1 →ᵃ[p.1] p.1) → Prop)

private def actual : Realization resetSignature.{u_1} :=
  realize _ (fun _ p S f => letI : Field p.1 := p.2; f ∈ S) (fun e => nomatch e)

private def erased : Realization resetSignature.{u_1} :=
  realize _ (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := resetSignature.{u_1}
  Law O := ∀ {K : Type u_1} [fK : Field K] [Finite K],
    Nat.card {f : K →ᵃ[K] K // O.readout () ⟨K, fK⟩ (resets (K := K)) f} = Nat.card K + 1

private theorem erased_fails : ¬ arena.{u_1}.Law erased := by
  intro h
  let K := ProbeField.{u_1}
  let : IsEmpty {f : K →ᵃ[K] K // erased.readout () ⟨K, inferInstance⟩ resets f} :=
    ⟨fun f => f.property⟩
  have hcard := @h K inferInstance inferInstance
  rw [Nat.card_of_isEmpty] at hcard
  exact Nat.succ_ne_zero _ hcard.symm

private theorem actual_dependence : ObservationalDependence resetSignature.{u_1} actual := by
  intro _
  let K := ProbeField.{u_1}
  refine ⟨⟨K, inferInstance⟩, resets (K := K), ⊥, ?_⟩
  intro h
  have hm : AffineMap.const K K 0 ∈ resets := Or.inr ⟨0, rfl⟩
  have e := congrFun h (AffineMap.const K K 0)
  change (AffineMap.const K K 0 ∈ resets (K := K)) =
    (AffineMap.const K K 0 ∈ (⊥ : Submonoid (K →ᵃ[K] K))) at e
  exact Division.zero_constant_ne_identity K (Submonoid.mem_bot.mp (Eq.mp e hm))

def family : Registration arena.{u_1} (type_of% @resets_card.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@resets_card.{u_1}, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@resets_card.{u_1}) (Realization resetSignature.{u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AffineReset.resets_card.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision.ResetCard.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize resetSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "arg", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ResetCard

namespace LiftCard

private abbrev liftSignature : Signature :=
  signature FieldParams.{u_1}
    (fun p => letI : Field p.1 := p.2
      Submonoid (Function.End (p.1 × (p.1 ≃ᵃ[p.1] p.1))))
    (fun p => letI : Field p.1 := p.2
      Function.End (p.1 × (p.1 ≃ᵃ[p.1] p.1)) → Prop)

private def actual : Realization liftSignature.{u_1} :=
  realize _ (fun _ p S f => letI : Field p.1 := p.2; f ∈ S) (fun e => nomatch e)

private def erased : Realization liftSignature.{u_1} :=
  realize _ (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := liftSignature.{u_1}
  Law O := ∀ {K : Type u_1} [fK : Field K] [Finite K],
    Nat.card {f : Function.End (K × (K ≃ᵃ[K] K)) //
      O.readout () ⟨K, fK⟩ (liftMonoid (K := K)) f} = (Nat.card K + 1) * Nat.card (K ≃ᵃ[K] K)

private abbrev ProbeUnit := ProbeField.{u_1} ≃ᵃ[ProbeField.{u_1}] ProbeField.{u_1}

private abbrev ProbeEnd := Function.End (ProbeField.{u_1} × ProbeUnit.{u_1})

private theorem erased_fails : ¬ arena.{u_1}.Law erased := by
  intro h
  let : IsEmpty {f : ProbeEnd.{u_1} //
      erased.readout () ⟨ProbeField.{u_1}, inferInstance⟩ liftMonoid f} :=
    ⟨fun f => f.property⟩
  let : Finite ProbeUnit.{u_1} :=
    Finite.of_injective (fun f : ProbeUnit.{u_1} => (f : ProbeField.{u_1} → ProbeField.{u_1}))
      (fun _ _ h => AffineEquiv.ext (congrFun h))
  have hcard := @h ProbeField.{u_1} inferInstance inferInstance
  rw [Nat.card_of_isEmpty] at hcard
  exact (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.card_pos (α := ProbeUnit.{u_1})))) hcard.symm

private theorem actual_dependence : ObservationalDependence liftSignature.{u_1} actual := by
  intro _
  refine ⟨⟨ProbeField.{u_1}, inferInstance⟩, liftMonoid, ⊥, ?_⟩
  intro h
  let t := Idempotent.translation.{u_1}
  let lift : ProbeEnd.{u_1} := fun x => (t x.1, t * x.2)
  have hm : lift ∈ liftMonoid := ⟨(1, t), rfl⟩
  have e := congrFun h lift
  change (lift ∈ liftMonoid (K := ProbeField.{u_1})) = (lift ∈ (⊥ : Submonoid ProbeEnd.{u_1})) at e
  have eq := Submonoid.mem_bot.mp (Eq.mp e hm)
  have hz := congrArg (fun f : ProbeEnd.{u_1} => (f (0, 1)).2) eq
  change t * 1 = 1 at hz
  exact Idempotent.translation_ne_one (by simpa using hz)

def family : Registration arena.{u_1} (type_of% @liftMonoid_card.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@liftMonoid_card.{u_1}, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@liftMonoid_card.{u_1}) (Realization liftSignature.{u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AffineReset.liftMonoid_card.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision.LiftCard.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize liftSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "arg", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LiftCard

namespace LiftDivision

private abbrev quotientSignature : Signature :=
  signature FieldParams.{u_1}
    (fun p => letI : Field p.1 := p.2; liftMonoid (K := p.1) →* (p.1 →ᵃ[p.1] p.1))
    (fun p => letI : Field p.1 := p.2; liftMonoid (K := p.1) → (p.1 →ᵃ[p.1] p.1))

private def actual : Realization quotientSignature.{u_1} :=
  realize _ (fun _ p q => letI : Field p.1 := p.2; ⇑q) (fun e => nomatch e)

private def erased : Realization quotientSignature.{u_1} :=
  realize _ (fun _ p _ _ => letI : Field p.1 := p.2; 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := quotientSignature.{u_1}
  Law O := ∀ {K : Type u_1} [fK : Field K],
    (∃ j : liftMonoid (K := K) →* regularResetWreath (K := K), Function.Injective j) ∧
      (∃ q : liftMonoid (K := K) →* (K →ᵃ[K] K), Function.Surjective q ∧
        ∀ (r : resets (K := K)) (g : K ≃ᵃ[K] K),
          O.readout () ⟨K, fK⟩ q (liftCoordinates (r, g)) = r.val * (g : K →ᵃ[K] K)) ∧
      ∀ (r s : resets (K := K)) (g h : K ≃ᵃ[K] K),
        liftCoordinates (r, g) * liftCoordinates (s, h) =
          liftCoordinates (r * conjugateReset g s, g * h)

private theorem erased_fails : ¬ arena.{u_1}.Law erased := by
  intro h
  let K := ProbeField.{u_1}
  let r : resets (K := K) := ⟨AffineMap.const K K 0, Or.inr ⟨0, rfl⟩⟩
  obtain ⟨_, ⟨_, _, hq⟩, _⟩ := @h K inferInstance
  have h0 := hq r 1
  change (1 : K →ᵃ[K] K) = AffineMap.const K K 0 * 1 at h0
  rw [mul_one] at h0
  exact Division.zero_constant_ne_identity K h0.symm

private theorem actual_dependence : ObservationalDependence quotientSignature.{u_1} actual := by
  intro _
  let K := ProbeField.{u_1}
  obtain ⟨_, ⟨q, hq, _⟩, _⟩ := liftMonoid_divides_regularResetWreath (K := K)
  refine ⟨⟨K, inferInstance⟩, q, 1, ?_⟩
  intro h
  obtain ⟨v, hv⟩ := hq (AffineMap.const K K 0)
  exact Division.zero_constant_ne_identity K (hv.symm.trans (congrFun h v))

def family : Registration arena.{u_1} (type_of% @liftMonoid_divides_regularResetWreath.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@liftMonoid_divides_regularResetWreath.{u_1}, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@liftMonoid_divides_regularResetWreath.{u_1}) (Realization quotientSignature.{u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AffineReset.liftMonoid_divides_regularResetWreath.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision.LiftDivision.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quotientSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "arg", "body", "arg",
        "body", "body", "fn", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LiftDivision

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.ResetWreathDivision
