import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Arith.Congruence.InertOctantClock

/-! The observed value is the clock denominator's `p`-adic exponent.
At `H = 1/9` and the primitive pivot `(2,2,1)/3`, replacing it by zero
falsifies the concluding equality. -/

namespace Reg.D5.S3.Arith.Congruence.InertOctantClock

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.Congruence.InertOctantClock

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p b => padicValNat p b) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b i j k d p : ℕ}
    (_ha : 0 < a) (_hb : 0 < b) (_hd : 0 < d)
    (_hab : Nat.Coprime a b) (_hprimitive : Nat.Coprime d (Nat.gcd i (Nat.gcd j k)))
    (_hp : p.Prime) (_hp4 : p % 4 = 3) (_hpb : p ∣ b)
    (_hsphere : i ^ 2 + j ^ 2 + k ^ 2 = d ^ 2)
    (_hclock : a ^ 2 * d ^ 2 + 2 * i * j * a * b = k ^ 2 * b ^ 2),
    p ∣ d ∧ (¬ p ∣ i) ∧ (¬ p ∣ j) ∧ (¬ p ∣ k) ∧
      R.readout () p b = 2 * padicValNat p d

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have witness := @law 1 9 2 2 1 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have exponent := witness.2.2.2.2
  change (0 : ℕ) = 2 * padicValNat 3 3 at exponent
  rw [padicValNat_base (by decide : 1 < 3)] at exponent
  exact (by decide : ¬ (0 : ℕ) = 2 * 1) exponent

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨3, 3, 9, ?_⟩
  change padicValNat 3 3 ≠ padicValNat 3 9
  have h3 : padicValNat 3 3 = 1 := padicValNat_base (by decide)
  have h9 : padicValNat 3 9 = 2 := padicValNat_base_pow (by decide) 2
  rw [h3, h9]
  decide

def evidence : Registration arena (type_of% (@clock_denominator_exponent)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@clock_denominator_exponent, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clock_denominator_exponent) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Congruence.InertOctantClock.clock_denominator_exponent.audit
  realizationName := `Reg.D5.S3.Arith.Congruence.InertOctantClock.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p b => padicValNat p b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Congruence.InertOctantClock
    definition := none
    -- The final equality reads padicValNat p b. Its argument b precedes p
    -- in the source telescope, so select that operand directly.
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Arith.Congruence.InertOctantClock
