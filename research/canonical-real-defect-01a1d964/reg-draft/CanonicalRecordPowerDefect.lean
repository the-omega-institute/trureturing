import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect
import Reg.Support.SingleDependentReadout

/-! Source-bound audit families for the real defect and integer first loss. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect

open LeanInformationAudit Real
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.GoldenResource.ActualReserve.HarmonicReference (referencePrice)
open _root_.D5.S3.Arith.GoldenResource.ActualReserve.ActualReservePrimeMask (actualDefect)
open _root_.D5.S3.Arith.Robin.ActualTwoPriceDefect (strictInteger)
open _root_.D5.S3.Arith.Robin.PriceRecord.ActualBoundaryPriceLocalization (FullRecord)
open _root_.D5.S3.Arith.Robin.PriceRecord.ActualBalancedCutoff (firstLayerPrice)
open _root_.D5.S3.Arith.Robin.PriceRecord.ActualRecordHigherLayerResidual
  (lossPrimes layerLoss completeFirstLayerLoss)
open _root_.D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect

private theorem exists_large_prime : ∃ p : ℕ, exp 4 ≤ (p : ℝ) ∧ p.Prime := by
  obtain ⟨k, hk⟩ := exists_nat_ge (exp 4)
  obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes k
  have hkpR : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hkp
  exact ⟨p, hk.trans hkpR, hp⟩

private theorem prime_first_loss_pos {p : ℕ} (hp : p.Prime) (hlarge : exp 4 ≤ (p : ℝ)) :
    0 < completeFirstLayerLoss (p : ℝ) (strictInteger (firstLayerPrice ((p : ℝ) + 1))) := by
  have hfirst : completeFirstLayerLoss (p : ℝ)
      (strictInteger (firstLayerPrice ((p : ℝ) + 1))) =
      1 / (p : ℝ) - log (1 + 1 / (p : ℝ)) := by
    simpa only [if_pos hp] using canonical_integer_first_loss p hlarge
  rw [hfirst]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hinv : 0 < 1 / (p : ℝ) := one_div_pos.mpr hp0
  have hlog := log_lt_sub_one_of_pos
    (show 0 < 1 + 1 / (p : ℝ) by linarith only [hinv])
    (show 1 + 1 / (p : ℝ) ≠ 1 by linarith only [hinv])
  linarith only [hlog]

namespace RecordDefect

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ X => actualDefect X (strictInteger (firstLayerPrice (X + 1))))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law V := ∀ (X : ℝ) (_hX : exp 4 ≤ X),
    let q := referencePrice X
    let mu := firstLayerPrice (X + 1)
    let m := strictInteger mu
    let M := higherInventoryMismatch X m
    let R := actualDefect X m - completeFirstLayerLoss X m
    let D := V.readout () () X
    0 < mu ∧ 2 ≤ m ∧ FullRecord m mu ∧
      (∀ p : ℕ, p ∈ m.primeFactors ↔ p.Prime ∧ (p : ℝ) < X + 1) ∧
      (1 - 3 / X) * q ≤ mu ∧ mu < q ∧
      M ≤ 800 * log X ^ 2 ∧
      0 ≤ R ∧ R ≤ 2400 * log X / X ^ 2 ∧
      (∀ p ∈ lossPrimes X m, layerLoss X m p 1 ≠ 0 →
        X - 1 / 2 < (p : ℝ) ∧ (p : ℝ) < X + 1) ∧
      0 ≤ completeFirstLayerLoss X m ∧ completeFirstLayerLoss X m ≤ 5 / X ^ 2 ∧
      0 ≤ D ∧ D ≤ (2400 * log X + 5) / X ^ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hD, _⟩ := h (exp 4) le_rfl
  change (0 : ℝ) ≤ -1 at hD
  norm_num at hD

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _role
  obtain ⟨p, hpLarge, hp⟩ := exists_large_prime
  let Dp := actual.readout () () (p : ℝ)
  obtain ⟨_, _, _, _, _, _, _, hR, _⟩ := canonical_record_power_defect (p : ℝ) hpLarge
  have hrem : 0 ≤ Dp -
      completeFirstLayerLoss (p : ℝ) (strictInteger (firstLayerPrice ((p : ℝ) + 1))) := hR
  have hDp : 0 < Dp := (prime_first_loss_pos hp hpLarge).trans_le (sub_nonneg.mp hrem)
  let Y := max (p : ℝ) (2405 / Dp) + 1
  have hpY : (p : ℝ) < Y := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hcut : 2405 / Dp < Y := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hYlarge : exp 4 ≤ Y := hpLarge.trans hpY.le
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hYone : 1 ≤ Y := by linarith only [hp2, hpY]
  have hYpos : 0 < Y := zero_lt_one.trans_le hYone
  have hlog := log_le_sub_one_of_pos hYpos
  have henv : (2400 * log Y + 5) / Y ^ 2 ≤ 2405 / Y := by
    calc
      _ ≤ (2405 * Y) / Y ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only [hlog, hYone]) (sq_nonneg Y)
      _ = _ := by field_simp [hYpos.ne'] <;> ring
  have hsmall : 2405 / Y < Dp := by
    apply (div_lt_iff₀ hYpos).mpr
    simpa only [mul_comm Y Dp] using (div_lt_iff₀ hDp).mp hcut
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hhi⟩ :=
    canonical_record_power_defect Y hYlarge
  have hYread : actual.readout () () Y ≤ (2400 * log Y + 5) / Y ^ 2 := hhi
  exact ⟨(), (p : ℝ), Y, ne_of_gt (hYread.trans_lt (henv.trans_lt hsmall))⟩

def family : Registration arena (type_of% @canonical_record_power_defect) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@canonical_record_power_defect, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_record_power_defect) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect.canonical_record_power_defect.__information_unit
  realizationName :=
    `Reg.D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect.RecordDefect.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Source-derived candidate path to the value of D. Inspector readback is pending.
      path := #["body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms canonical_record_power_defect
#print axioms family
#print axioms registration

end RecordDefect

namespace IntegerFirstLoss

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature
    (fun _ _ N => completeFirstLayerLoss (N : ℝ) (strictInteger (firstLayerPrice ((N : ℝ) + 1))))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law V := ∀ (N : ℕ) (_hN : exp 4 ≤ (N : ℝ)),
    let mu := firstLayerPrice ((N : ℝ) + 1)
    let _m := strictInteger mu
    V.readout () () N =
      if N.Prime then 1 / (N : ℝ) - log (1 + 1 / (N : ℝ)) else 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hexp : exp (4 : ℝ) < 81 := by
    have hpow := pow_lt_pow_left₀ exp_one_lt_three (exp_pos _).le (by decide : (4 : ℕ) ≠ 0)
    rw [← exp_nat_mul] at hpow
    norm_num at hpow ⊢
    exact hpow
  have hlarge : exp 4 ≤ ((100 : ℕ) : ℝ) := hexp.le.trans (by norm_num)
  have hcomposite : ¬ (100 : ℕ).Prime := by decide
  have hbad : rejected.readout () () 100 = 0 := by
    simpa only [if_neg hcomposite] using h 100 hlarge
  change (-1 : ℝ) = 0 at hbad
  norm_num at hbad

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _role
  obtain ⟨p, hpLarge, hp⟩ := exists_large_prime
  have hpDouble : p ≤ 2 * p := by omega
  have hpDoubleR : (p : ℝ) ≤ ((2 * p : ℕ) : ℝ) := by exact_mod_cast hpDouble
  have hcomposite : ¬ (2 * p).Prime := Nat.not_prime_mul (by decide) hp.ne_one
  have hzero : actual.readout () () (2 * p) = 0 := by
    simpa only [if_neg hcomposite] using
      canonical_integer_first_loss (2 * p) (hpLarge.trans hpDoubleR)
  have hpos : 0 < actual.readout () () p := prime_first_loss_pos hp hpLarge
  refine ⟨(), p, 2 * p, ?_⟩
  change actual.readout () () p ≠ actual.readout () () (2 * p)
  rw [hzero]
  exact ne_of_gt hpos

def family : Registration arena (type_of% @canonical_integer_first_loss) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@canonical_integer_first_loss, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_integer_first_loss) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect.canonical_integer_first_loss.__information_unit
  realizationName :=
    `Reg.D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect.IntegerFirstLoss.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Source-derived candidate path to the left side of Eq. Inspector readback is pending.
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms canonical_integer_first_loss
#print axioms family
#print axioms registration

end IntegerFirstLoss

end Reg.D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect
