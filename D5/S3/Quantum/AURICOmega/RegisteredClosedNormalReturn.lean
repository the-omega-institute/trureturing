/- GID: D5/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Registration transfers one based guard-square remainder to every ambient tangent probe. -/

module
prelude
public import D5.S3.Quantum.AURICOmega.ClosedNormalProbeDisplacement
public import D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility
import OmegaMath.Algebra.Quaternion.Shell
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.RegisteredClosedNormalReturn

open Omega
open D5.S3.Quantum.AURICOmega.ClosedNormalWordCongruence
open D5.S3.Quantum.AURICOmega.ClosedNormalProbeDisplacement
open D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility

/-- The left numerator paired with a cleared right normal factor. -/
@[expose] public def leftNormalFactors (base : Quaternion) (guard : Int) (squaredNorm : Nat)
    (offset : Nat → Quaternion) (i : Nat) : Quaternion :=
  (Quaternion.scalar (Int.ofNat squaredNorm)).add
    ((offsetNormal base guard (offset i.succ)).mul (offsetNormal base guard (offset i)).conj)

private theorem edge_registration (start finish : Quaternion) (squaredNorm : Nat)
    (startNorm : Eq start.normSq squaredNorm) (finishNorm : Eq finish.normSq squaredNorm) :
    let coefficient := Quaternion.scalar (Int.ofNat squaredNorm)
    Eq ((coefficient.add (finish.mul start.conj)).mul start)
      (finish.mul (legNumerator squaredNorm start finish)) :=
  let n := Int.ofNat squaredNorm
  let coefficient := Quaternion.scalar n
  have startScalar := (Quaternion.conj_mul_eq_normSq start).trans
    (congrArg (fun k => Quaternion.scalar (Int.ofNat k)) startNorm)
  have finishScalar := (Quaternion.mul_conj_eq_normSq finish).trans
    (congrArg (fun k => Quaternion.scalar (Int.ofNat k)) finishNorm)
  have leftTerm : Eq ((finish.mul start.conj).mul start) (Quaternion.scale n finish) :=
    (Quaternion.mul_assoc finish start.conj start).trans
      ((congrArg finish.mul startScalar).trans (Quaternion.mul_scalar n finish))
  have rightTerm : Eq (finish.mul (finish.conj.mul start)) (Quaternion.scale n start) :=
    (Quaternion.mul_assoc finish finish.conj start).symm.trans
      ((congrArg (fun q : Quaternion => q.mul start) finishScalar).trans (Quaternion.scalar_mul n start))
  have leftForm := (Quaternion.add_mul coefficient (finish.mul start.conj) start).trans
    (Eq.map₂ Quaternion.add (Quaternion.scalar_mul n start) leftTerm)
  have rightForm := (Quaternion.mul_add finish coefficient (finish.conj.mul start)).trans
    (Eq.map₂ Quaternion.add (Quaternion.mul_scalar n finish) rightTerm)
  leftForm.trans ((Quaternion.add_comm (Quaternion.scale n start) (Quaternion.scale n finish)).trans
    rightForm.symm)

/-- Later-on-left multiplication carries the initial normal to the current normal
between the two numerator products of every prefix. -/
public theorem normal_word_registration (base : Quaternion) (guard : Int)
    (squaredNorm length : Nat) (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm) :
    Eq ((wordProduct (leftNormalFactors base guard squaredNorm offset) length).mul
        (offsetNormal base guard (offset Nat.zero)))
      ((offsetNormal base guard (offset length)).mul
        (wordProduct (normalFactors base guard squaredNorm offset) length)) :=
  let normal := fun i => offsetNormal base guard (offset i)
  let left := leftNormalFactors base guard squaredNorm offset
  let right := normalFactors base guard squaredNorm offset
  let prefixIdentity := fun i => Eq ((wordProduct left i).mul (normal Nat.zero))
    ((normal i).mul (wordProduct right i))
  Nat.rec (motive := fun i => Nat.le i length → prefixIdentity i)
    (fun _ => (Quaternion.scalar_mul Int.one (normal Nat.zero)).trans
      (Quaternion.mul_scalar Int.one (normal Nat.zero)).symm)
    (fun i prior bound =>
      let leftPrefix := wordProduct left i
      let rightPrefix := wordProduct right i
      have step := edge_registration (normal i) (normal i.succ) squaredNorm
        (norm i (Nat.le_of_succ_le bound)) (norm i.succ bound)
      (Quaternion.mul_assoc (left i) leftPrefix (normal Nat.zero)).trans
        ((congrArg (left i).mul (prior (Nat.le_of_succ_le bound))).trans
          ((Quaternion.mul_assoc (left i) (normal i) rightPrefix).symm.trans
            ((congrArg (fun q : Quaternion => q.mul rightPrefix) step).trans
              (Quaternion.mul_assoc (normal i.succ) (right i) rightPrefix)))))
    length (Nat.le_refl length)

/-- The single based remainder gives the cleared ambient action on every probe
prepared by left multiplication by the initial normal. -/
public theorem registered_closed_normal_return (base : Quaternion) (guard : Int)
    (squaredNorm length : Nat) (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm)
    (closed : Eq (offset length) (offset Nat.zero)) :
    let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
    let right := wordProduct (normalFactors base guard squaredNorm offset) length
    let start := offsetNormal base guard (offset Nat.zero)
    let coefficient := scalarPower (doubledNorm squaredNorm) length
    let guardSquare := guard.mul guard
    Exists (fun remainder =>
      And (Eq right ((Quaternion.scalar coefficient).add (Quaternion.scale guardSquare remainder)))
        (∀ probe : Quaternion,
          let commutator := (remainder.mul probe).sub (probe.mul remainder)
          Eq (bilateral left right (start.mul probe))
            ((Quaternion.scale (Int.ofNat right.normSq) (start.mul probe)).add
              (Quaternion.scale guardSquare ((start.mul commutator).mul right.conj))))) :=
  let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
  let right := wordProduct (normalFactors base guard squaredNorm offset) length
  let start := offsetNormal base guard (offset Nat.zero)
  let guardSquare := guard.mul guard
  have registration : Eq (left.mul start) (start.mul right) :=
    (normal_word_registration base guard squaredNorm length offset norm).trans
      (congrArg (fun q : Quaternion => (offsetNormal base guard q).mul right) closed)
  (closed_normal_probe_displacement base guard squaredNorm length offset norm closed).elim
    (fun remainder witness => Exists.intro remainder ⟨witness.left, fun probe =>
      let commutator := (remainder.mul probe).sub (probe.mul remainder)
      let baseline := Quaternion.scale (Int.ofNat right.normSq) probe
      let correction := Quaternion.scale guardSquare (commutator.mul right.conj)
      have registeredInput : Eq (left.mul (start.mul probe)) (start.mul (right.mul probe)) :=
        (Quaternion.mul_assoc left start probe).symm.trans
          ((congrArg (fun q : Quaternion => q.mul probe) registration).trans
            (Quaternion.mul_assoc start right probe))
      have basedAction : Eq (bilateral left right (start.mul probe))
          (start.mul ((right.mul probe).mul right.conj)) :=
        (congrArg (fun q : Quaternion => q.mul right.conj) registeredInput).trans
          (Quaternion.mul_assoc start (right.mul probe) right.conj)
      have correctionTerm := (Quaternion.scale_mul_right guardSquare start (commutator.mul right.conj)).trans
        (congrArg (Quaternion.scale guardSquare) (Quaternion.mul_assoc start commutator right.conj).symm)
      basedAction.trans ((congrArg start.mul (witness.right probe)).trans
        ((Quaternion.mul_add start baseline correction).trans
          (Eq.map₂ Quaternion.add (Quaternion.scale_mul_right (Int.ofNat right.normSq) start probe)
            correctionTerm)))⟩)

end D5.S3.Quantum.AURICOmega.RegisteredClosedNormalReturn
