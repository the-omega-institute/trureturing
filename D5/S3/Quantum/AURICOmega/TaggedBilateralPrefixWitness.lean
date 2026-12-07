/- GID: D5/S3/Quantum/AURICOmega/TaggedBilateralPrefixWitness
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/TaggedBilateralPrefixWitness
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact transport of an integer readout through an integral normalized bilateral route. -/

module
prelude
public import D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility
import all D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility
import all OmegaInit.Data.Int.Lemmas
import all OmegaInit.Data.Int.Order
import all OmegaInit.Data.Nat.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.TaggedBilateralPrefixWitness

open Omega Omega.Arithmetic TaggedBilateralDivisibility

/-- Transport an integral witness through the numerator of an exact rational
bilateral isometry. Its dot product with the new input is multiplied by the
ordinary denominator, so denominator-coprime guards stay coprime to it. -/
public theorem dot_after_bilateral_step (left right input witness output : Quaternion)
    (denominator : Nat) (nonzero : Not (Eq denominator Nat.zero))
    (norm : Eq (right.normSq.mul left.normSq) (denominator.mul denominator))
    (step : Eq (bilateral left right input)
      (Quaternion.scale (Int.ofNat denominator) output)) :
    Eq (output.dot (bilateral left right witness))
      ((Int.ofNat denominator).mul (input.dot witness)) :=
  let d := Int.ofNat denominator
  let transformedWitness := bilateral left right witness
  let dot := input.dot witness
  have leftEq : Eq ((bilateral left right input).dot transformedWitness)
      (d.mul (output.dot transformedWitness)) :=
    (congrArg (fun q : Quaternion => q.dot transformedWitness) step).trans
      (Quaternion.dot_scale d output transformedWitness)
  have rightEq : Eq ((bilateral left right input).dot transformedWitness) (d.mul (d.mul dot)) :=
    (bilateral_readout left right input witness).trans
      ((congrArg (fun n : Nat => (Int.ofNat n).mul dot) norm).trans
        ((congrArg (fun s : Int => s.mul dot) (Int.ofNat_mul_ofNat denominator denominator).symm).trans
          (Int.mul_assoc d d dot)))
  Int.eq_of_mul_eq_mul_left (fun hz => nonzero (Int.ofNat_inj.mp hz))
    (leftEq.symm.trans rightEq)

private theorem gcd_eq_one_mul (guard a b : Nat)
    (ha : Eq (gcd guard a) Nat.one) (hb : Eq (gcd guard b) Nat.one) :
    Eq (gcd guard (a.mul b)) Nat.one :=
  let common := gcd guard (a.mul b)
  have dividesGuard : Dvd common guard := gcd_dvd_left guard (a.mul b)
  have coprimeA : Eq (gcd common a) Nat.one :=
    dvd_one (Eq.subst (motive := Dvd (gcd common a)) ha
      (dvd_gcd (dvd_trans (gcd_dvd_left common a) dividesGuard)
        (gcd_dvd_right common a)))
  have dividesB : Dvd common b :=
    dvd_of_dvd_mul_of_gcd_eq_one coprimeA (gcd_dvd_right guard (a.mul b))
  dvd_one (Eq.subst (motive := Dvd common) hb (dvd_gcd dividesGuard dividesB))

public theorem transported_guard_coprime_prefix
    (length guard : Nat) (left right input : Nat → Quaternion)
    (denominator : Nat → Nat) (initialWitness : Quaternion)
    (seed : Eq (gcd guard ((input Nat.zero).dot initialWitness).natAbs) Nat.one)
    (nonzero : ∀ i, Nat.lt i length → Not (Eq (denominator i) Nat.zero))
    (norm : ∀ i, Nat.lt i length →
      Eq ((right i).normSq.mul (left i).normSq)
        ((denominator i).mul (denominator i)))
    (integral : ∀ i, Nat.lt i length →
      Eq (bilateral (left i) (right i) (input i))
        (Quaternion.scale (Int.ofNat (denominator i)) (input i.succ)))
    (coprimeDenominator : ∀ i, Nat.lt i length →
      Eq (gcd guard (denominator i)) Nat.one) :
    Exists (fun witness : Nat → Quaternion =>
      And (Eq (witness Nat.zero) initialWitness)
        (And (∀ i, Eq (witness i.succ) (bilateral (left i) (right i) (witness i)))
          (∀ i, Nat.le i length →
            Eq (gcd guard ((input i).dot (witness i)).natAbs) Nat.one))) :=
  let witness : Nat → Quaternion :=
    Nat.rec initialWitness (fun i w => bilateral (left i) (right i) w)
  have preserved : ∀ i, Nat.le i length →
      Eq (gcd guard ((input i).dot (witness i)).natAbs) Nat.one :=
    Nat.rec (motive := fun i => Nat.le i length →
      Eq (gcd guard ((input i).dot (witness i)).natAbs) Nat.one)
      (fun _ => seed)
      (fun i ih bound =>
        have within : Nat.lt i length := Nat.lt_of_succ_le bound
        have dotStep : Eq ((input i.succ).dot (witness i.succ))
            ((Int.ofNat (denominator i)).mul ((input i).dot (witness i))) :=
          dot_after_bilateral_step (left i) (right i) (input i) (witness i)
            (input i.succ) (denominator i) (nonzero i within) (norm i within)
            (integral i within)
        have absStep : Eq ((input i.succ).dot (witness i.succ)).natAbs
            ((denominator i).mul ((input i).dot (witness i)).natAbs) :=
          (congrArg Int.natAbs dotStep).trans
            (Int.natAbs_mul (Int.ofNat (denominator i)) ((input i).dot (witness i)))
        (congrArg (gcd guard) absStep).trans
          (gcd_eq_one_mul guard (denominator i) ((input i).dot (witness i)).natAbs
            (coprimeDenominator i within) (ih (Nat.le_of_succ_le bound))))
  Exists.intro witness (And.intro rfl (And.intro (fun _ => rfl) preserved))

end D5.S3.Quantum.AURICOmega.TaggedBilateralPrefixWitness
