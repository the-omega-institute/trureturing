/- GID: D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/TaggedBilateralDivisibility
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Radial tags determine the exact divisibility test of a normalized bilateral quaternion rule. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
public import OmegaMath.Arithmetic.Euclidean.GCD
import all OmegaInit.Data.Int.Lemmas
import all OmegaInit.Data.Int.Order
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility

open Omega Omega.Arithmetic

/-- The integer numerator of a two-sided quaternion rule. -/
@[expose] public def bilateral (left right input : Quaternion) : Quaternion :=
  (left.mul input).mul right.conj

private theorem bilateral_scale (left right input : Quaternion) (tag : Int) :
    Eq (bilateral left right (Quaternion.scale tag input))
      (Quaternion.scale tag (bilateral left right input)) :=
  (congrArg (fun q : Quaternion => q.mul right.conj)
    (Quaternion.scale_mul_right tag left input)).trans
    (Quaternion.scale_mul_left tag (left.mul input) right.conj)

private theorem bilateral_readout (left right input witness : Quaternion) :
    Eq ((bilateral left right input).dot (bilateral left right witness))
      ((Int.ofNat (right.normSq.mul left.normSq)).mul (input.dot witness)) :=
  let observation := input.dot witness
  have leftEq : Eq ((left.mul input).dot (left.mul witness))
      ((Int.ofNat left.normSq).mul observation) :=
    (Quaternion.dot_mul_left left input witness).trans
      (congrArg (fun n => n.mul observation) left.normSq_cast.symm)
  have rightEq : Eq (right.conj.dot right.conj) (Int.ofNat right.normSq) :=
    (Quaternion.dot_conj right right).trans right.normSq_cast.symm
  (Quaternion.dot_mul_right right.conj (left.mul input) (left.mul witness)).trans
    ((Eq.map₂ Int.mul rightEq leftEq).trans
      ((Int.mul_assoc (Int.ofNat right.normSq) (Int.ofNat left.normSq) observation).symm.trans
        (congrArg (fun k => k.mul observation) (Int.ofNat_mul_ofNat _ _))))

private theorem scale_nat_mul (a b : Nat) (q : Quaternion) :
    Eq (Quaternion.scale (Int.ofNat a) (Quaternion.scale (Int.ofNat b) q))
      (Quaternion.scale (Int.ofNat (a.mul b)) q) :=
  (Quaternion.scale_mul q (Int.ofNat a) (Int.ofNat b)).trans
    (congrArg (fun k => Quaternion.scale k q) (Int.ofNat_mul_ofNat a b))

private theorem tagged_readout (left right input witness : Quaternion) (currentTag outputTag : Nat) :
    let normFactor := right.normSq.mul left.normSq
    Eq ((Quaternion.scale (Int.ofNat outputTag)
        (bilateral left right (Quaternion.scale (Int.ofNat currentTag) input))).dot
          (bilateral left right witness)).natAbs
      (outputTag.mul (currentTag.mul (normFactor.mul (input.dot witness).natAbs))) :=
  let n := Int.ofNat (right.normSq.mul left.normSq)
  let c := Int.ofNat currentTag
  let o := Int.ofNat outputTag
  let b := bilateral left right input
  let v := bilateral left right witness
  let observation := input.dot witness
  have inputTag : Eq ((bilateral left right (Quaternion.scale c input)).dot v)
      (c.mul (n.mul observation)) :=
    (congrArg (fun q : Quaternion => q.dot v) (bilateral_scale left right input c)).trans
      ((Quaternion.dot_scale c b v).trans (congrArg c.mul (bilateral_readout left right input witness)))
  have bothTags := (Quaternion.dot_scale o (bilateral left right (Quaternion.scale c input)) v).trans
    (congrArg o.mul inputTag)
  (congrArg Int.natAbs bothTags).trans
    ((Int.natAbs_mul o (c.mul (n.mul observation))).trans
      (congrArg outputTag.mul ((Int.natAbs_mul c (n.mul observation)).trans
        (congrArg currentTag.mul (Int.natAbs_mul n observation)))))

/-- The guard cannot pass unless it divides the input tag. This obstruction
applies even when the original, untagged denominator does not divide. -/
public theorem tagged_step_requires_guard (left right input witness result : Quaternion)
    (guard denominator currentTag outputTag : Nat)
    (coprime : Eq (gcd guard
      (outputTag.mul ((right.normSq.mul left.normSq).mul (input.dot witness).natAbs))) Nat.one)
    (step : Eq (Quaternion.scale (Int.ofNat (guard.mul denominator)) result)
      (Quaternion.scale (Int.ofNat outputTag)
        (bilateral left right (Quaternion.scale (Int.ofNat currentTag) input)))) :
    Dvd guard currentTag :=
  let divisor := Int.ofNat (guard.mul denominator)
  let numerator := Quaternion.scale (Int.ofNat outputTag)
    (bilateral left right (Quaternion.scale (Int.ofNat currentTag) input))
  let readout := bilateral left right witness
  let factor := (right.normSq.mul left.normSq).mul (input.dot witness).natAbs
  let quotient := (result.dot readout).natAbs
  have read : Eq ((Quaternion.scale divisor result).dot readout).natAbs
      (numerator.dot readout).natAbs :=
    congrArg (fun q : Quaternion => (q.dot readout).natAbs) step
  have divides : Eq ((outputTag.mul factor).mul currentTag)
      (guard.mul (denominator.mul quotient)) :=
    (Nat.mul_assoc outputTag factor currentTag).trans
      ((congrArg outputTag.mul (Nat.mul_comm factor currentTag)).trans
        ((tagged_readout left right input witness currentTag outputTag).symm.trans
          (read.symm.trans
            ((congrArg Int.natAbs (Quaternion.dot_scale divisor result readout)).trans
              ((Int.natAbs_mul divisor (result.dot readout)).trans
                (Nat.mul_assoc guard denominator quotient))))))
  dvd_of_dvd_mul_of_gcd_eq_one coprime (Exists.intro (denominator.mul quotient) divides)

/-- An integral untagged update with a guard-coprime readout, output tag and
bilateral norm factors passes the divisibility test exactly when the guard
divides the input tag. The existential quotient encodes coordinatewise
divisibility in the integer quaternion carrier. -/
public theorem tagged_step_iff (left right input witness untaggedOutput : Quaternion)
    (guard denominator currentTag outputTag : Nat)
    (coprime : Eq (gcd guard
      (outputTag.mul ((right.normSq.mul left.normSq).mul (input.dot witness).natAbs))) Nat.one)
    (integral : Eq (bilateral left right input)
      (Quaternion.scale (Int.ofNat denominator) untaggedOutput)) :
    Iff
      (Exists (fun result : Quaternion =>
        Eq (Quaternion.scale (Int.ofNat (guard.mul denominator)) result)
          (Quaternion.scale (Int.ofNat outputTag)
            (bilateral left right (Quaternion.scale (Int.ofNat currentTag) input)))))
      (Dvd guard currentTag) :=
  let inputScale := Int.ofNat currentTag
  let outputScale := Int.ofNat outputTag
  let divisor := Int.ofNat (guard.mul denominator)
  let numerator := Quaternion.scale outputScale
    (bilateral left right (Quaternion.scale inputScale input))
  Iff.intro
    (fun enabled => enabled.elim (fun result step =>
      tagged_step_requires_guard left right input witness result guard denominator currentTag outputTag
        coprime step))
    (fun divides => divides.elim (fun quotient tagEq =>
      let result := Quaternion.scale (Int.ofNat (outputTag.mul quotient)) untaggedOutput
      have taggedInput : Eq (bilateral left right (Quaternion.scale inputScale input))
          (Quaternion.scale (Int.ofNat (currentTag.mul denominator)) untaggedOutput) :=
        (bilateral_scale left right input inputScale).trans
          ((congrArg (Quaternion.scale inputScale) integral).trans
            (scale_nat_mul currentTag denominator untaggedOutput))
      have finalTag : Eq ((guard.mul denominator).mul (outputTag.mul quotient))
          (outputTag.mul (currentTag.mul denominator)) :=
        (Nat.mul_right_comm guard denominator (outputTag.mul quotient)).trans
          ((congrArg (fun n => n.mul denominator) (Nat.mul_left_comm guard outputTag quotient)).trans
            ((Nat.mul_assoc outputTag (guard.mul quotient) denominator).trans
              (congrArg (fun n => outputTag.mul (n.mul denominator)) tagEq.symm)))
      have scaledOutput : Eq (Quaternion.scale divisor result) numerator :=
        (scale_nat_mul (guard.mul denominator) (outputTag.mul quotient) untaggedOutput).trans
          ((congrArg (fun n => Quaternion.scale (Int.ofNat n) untaggedOutput) finalTag).trans
            ((scale_nat_mul outputTag (currentTag.mul denominator) untaggedOutput).symm.trans
              (congrArg (Quaternion.scale outputScale) taggedInput.symm)))
      Exists.intro result scaledOutput))

end D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility
