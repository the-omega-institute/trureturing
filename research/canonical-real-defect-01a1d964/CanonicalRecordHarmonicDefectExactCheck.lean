import D5.S3.Arith.Robin.PriceRecord.CanonicalRecordHarmonicDefect

set_option autoImplicit false

open Real Filter Asymptotics
open D5.S3.Arith.GoldenResource.ActualReserve.ActualReservePrimeMask (actualDefect)
open D5.S3.Arith.Robin.ActualTwoPriceDefect (strictInteger)
open D5.S3.Arith.Robin.PriceRecord.ActualBalancedCutoff (firstLayerPrice)
open D5.S3.Arith.Robin.PriceRecord.ActualRecordHigherLayerResidual
open D5.S3.Arith.Robin.PriceRecord.CanonicalRecordHarmonicDefect
open D5.S3.Arith.Robin.PriceRecord.CanonicalRecordPowerDefect

example (X : ℝ) (hX : max (exp 4) 729 ≤ X) :
    let m := strictInteger (firstLayerPrice (X + 1))
    let H := completeSecondLayerLoss X m + completeHigherLayerLoss X m
    0 ≤ H ∧ H ≤ 3 * (6 * log 2 + 1 + log (6 * log X)) / X ^ 2 :=
  canonical_record_higher_loss_bound hX

example (X : ℝ) (hX : max (exp 4) 729 ≤ X) :
    let m := strictInteger (firstLayerPrice (X + 1))
    let R := actualDefect X m - completeFirstLayerLoss X m
    let D := actualDefect X m
    0 ≤ R ∧ R ≤ 3 * (6 * log 2 + 1 + log (6 * log X)) / X ^ 2 ∧
    0 ≤ D ∧ D ≤ (3 * (6 * log 2 + 1 + log (6 * log X)) + 7 / 4) / X ^ 2 :=
  canonical_record_harmonic_defect hX

example :
    (fun X : ℝ =>
      let m := strictInteger (firstLayerPrice (X + 1))
      completeSecondLayerLoss X m + completeHigherLayerLoss X m) =o[atTop]
        (fun X : ℝ => log X / X ^ 2) :=
  canonical_record_higher_loss_isLittleO

example :
    (fun X : ℝ => actualDefect X (strictInteger (firstLayerPrice (X + 1)))) =o[atTop]
      (fun X : ℝ => log X / X ^ 2) :=
  canonical_record_defect_isLittleO

#check @canonical_record_higher_loss_bound
#check @canonical_record_harmonic_defect
#check @canonical_record_higher_loss_isLittleO
#check @canonical_record_defect_isLittleO
#print axioms canonical_record_higher_loss_bound
#print axioms canonical_record_harmonic_defect
#print axioms canonical_record_higher_loss_isLittleO
#print axioms canonical_record_defect_isLittleO
#print axioms canonical_record_power_defect
