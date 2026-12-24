import D5.S3.Arith.FiniteFields.CalderiniOddSpectrum
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.GaloisField
import Reg.Support.UniverseSingleReadout

/-! Source-bound registration of the size-two multiplicity in the complete spectrum law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.FiniteFields.CalderiniOddSpectrum

open _root_.D5.S3.Arith.FiniteFields.CalderiniOddSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

universe u

noncomputable section

private abbrev Params := Σ F : Type u, Σ _ : Field F, Σ _ : Fintype F, DecidableEq F

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun _ => ℕ) (fun _ => ℕ)

private def observe (p : Params.{u}) : ℕ → ℕ :=
  @multiplicity p.1 p.2.1 p.2.2.1 p.2.2.2

private def actual : Realization signature.{u} :=
  realize signature (fun _ => observe) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {F : Type u} [field : Field F] [finite : Fintype F] [decEq : DecidableEq F]
    (m : ℕ) (_ : Odd m) (_ : 3 ≤ m) (_ : Fintype.card F = 2 ^ m),
    R.readout () ⟨F, field, finite, decEq⟩ 2 = 2 ^ (2 * m - 2) ∧
    multiplicity F 4 = 2 ^ (m - 2) * (2 ^ (m - 1) - 1) ∧
    multiplicity F 0 = (2 ^ m - 1) * 2 ^ m - multiplicity F 2 - multiplicity F 4 ∧
    ∀ k : ℕ, k ≠ 0 → k ≠ 2 → k ≠ 4 → multiplicity F k = 0

private abbrev Sample := ULift.{u} (GaloisField 2 3)

private theorem sample_card [Fintype Sample.{u}] :
    Fintype.card Sample.{u} = 2 ^ 3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_ulift]
  exact GaloisField.card 2 (n := 3) (by decide)

private theorem rejects : ¬ arena.{u}.Law rejected := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fintype Sample.{u} := Fintype.ofFinite _
  intro h
  have hz := (h (F := Sample.{u}) 3 (by decide) (by decide) sample_card).1
  change 0 = 16 at hz
  exact (show (0 : ℕ) ≠ 16 by decide) hz

private theorem dependence : ObservationalDependence signature.{u} actual := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fintype Sample.{u} := Fintype.ofFinite _
  intro role
  refine ⟨⟨Sample.{u}, inferInstance, inferInstance, inferInstance⟩, 2, 1, ?_⟩
  change multiplicity Sample.{u} 2 ≠ multiplicity Sample.{u} 1
  have h := result (F := Sample.{u}) 3 (by decide) (by decide) sample_card
  rw [h.1, h.2.2.2 1 (by decide) (by decide) (by decide)]
  decide

def family : Registration arena.{u} (type_of% @result.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.FiniteFields.CalderiniOddSpectrum.result.audit
  realizationName := `Reg.D5.S3.Arith.FiniteFields.CalderiniOddSpectrum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.FiniteFields.CalderiniOddSpectrum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.FiniteFields.CalderiniOddSpectrum
