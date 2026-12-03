/- GID: D5/S3/Quantum/AURICOmega/CoordinateNormalProbeEnergy
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/CoordinateNormalProbeEnergy
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Three coordinate probes give the isotropic energy of a registered normal return. -/

module
prelude
public import D5.S3.Quantum.AURICOmega.RegisteredClosedNormalReturn
import all OmegaMath.Algebra.Quaternion
import all OmegaInit.Data.Int.Lemmas
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.CoordinateNormalProbeEnergy

open Omega Omega.Quaternion.Polynomial
open D5.S3.Quantum.AURICOmega.ClosedNormalWordCongruence
open D5.S3.Quantum.AURICOmega.RegisteredClosedNormalReturn
open D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility

private def coordinatesSub (a b : Coordinates) : Coordinates :=
  ⟨a.w.sub b.w, a.x.sub b.x, a.y.sub b.y, a.z.sub b.z⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The sum of the two commutator energies is four times the imaginary
coordinate energy, with the perpendicular coordinate counted twice. -/
public theorem coordinate_normal_probe_energy (r : Quaternion) :
    let first : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
    let second : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
    let c₁ := (r.mul first).sub (first.mul r)
    let c₂ := (r.mul second).sub (second.mul r)
    Eq ((c₁.dot c₁).add (c₂.dot c₂))
      ((Int.two.mul Int.two).mul (((r.x.mul r.x).add (r.y.mul r.y)).add
        (Int.two.mul (r.z.mul r.z)))) :=
  let values := Values.cons r.w (.cons r.x (.cons r.y (.cons r.z .nil)))
  let q := Coordinates.variables Nat.zero
  let first : Coordinates := ⟨.zero, .one, .zero, .zero⟩
  let second : Coordinates := ⟨.zero, .zero, .one, .zero⟩
  let c₁ := coordinatesSub (q.mul first) (first.mul q)
  let c₂ := coordinatesSub (q.mul second) (second.mul q)
  let lhs := (c₁.dot c₁).add (c₂.dot c₂)
  let two := Expr.one.double
  let rhs := (two.mul two).mul ((q.x.sq.add q.y.sq).add (two.mul q.z.sq))
  lhs.sound rhs values rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem coordinate_normal_probe_trace_energy (r : Quaternion) :
    let first : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
    let second : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
    let third : Quaternion := ⟨Int.zero, Int.zero, Int.zero, Int.one⟩
    let comm := fun probe => (r.mul probe).sub (probe.mul r)
    let energy := fun probe : Quaternion => probe.dot probe
    Eq (((energy (comm first)).add (energy (comm second))).add (energy (comm third)))
      (((Int.two.mul Int.two).mul Int.two).mul
        (((r.x.mul r.x).add (r.y.mul r.y)).add (r.z.mul r.z))) :=
  let values := Values.cons r.w (.cons r.x (.cons r.y (.cons r.z .nil)))
  let q := Coordinates.variables Nat.zero
  let first : Coordinates := ⟨.zero, .one, .zero, .zero⟩
  let second : Coordinates := ⟨.zero, .zero, .one, .zero⟩
  let third : Coordinates := ⟨.zero, .zero, .zero, .one⟩
  let comm := fun probe => coordinatesSub (q.mul probe) (probe.mul q)
  let energy := fun probe : Coordinates => probe.dot probe
  let lhs := ((energy (comm first)).add (energy (comm second))).add (energy (comm third))
  let two := Expr.one.double
  let eight := (two.mul two).mul two
  let rhs := eight.mul ((q.x.sq.add q.y.sq).add q.z.sq)
  lhs.sound rhs values rfl

private def coordinatesAdd (a b : Coordinates) : Coordinates :=
  ⟨a.w.add b.w, a.x.add b.x, a.y.add b.y, a.z.add b.z⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem translated_difference (baseline correction : Quaternion) :
    Eq ((baseline.add correction).sub baseline) correction :=
  let values := Values.cons baseline.w (.cons baseline.x (.cons baseline.y (.cons baseline.z
    (.cons correction.w (.cons correction.x (.cons correction.y (.cons correction.z .nil)))))))
  let a := Coordinates.variables Nat.zero
  let b := Coordinates.variables Nat.zero.succ.succ.succ.succ
  let lhs := coordinatesSub (coordinatesAdd a b) a
  Quaternion.ext (lhs.w.sound b.w values rfl) (lhs.x.sound b.x values rfl)
    (lhs.y.sound b.y values rfl) (lhs.z.sound b.z values rfl)

private theorem correction_energy (guardSquare : Int) (start right commutator : Quaternion) :
    let correction := Quaternion.scale guardSquare ((start.mul commutator).mul right.conj)
    let multiplier := ((guardSquare.mul guardSquare).mul (right.dot right)).mul (start.dot start)
    Eq (correction.dot correction) (multiplier.mul (commutator.dot commutator)) :=
  let unscaled := (start.mul commutator).mul right.conj
  let scaled := Quaternion.scale guardSquare unscaled
  let outer := guardSquare.mul guardSquare
  let n := start.dot start
  let m := right.dot right
  let energy := commutator.dot commutator
  have scaleEnergy :
      Eq (scaled.dot scaled) (outer.mul (unscaled.dot unscaled)) :=
    (Quaternion.dot_scale guardSquare unscaled scaled).trans
      ((congrArg guardSquare.mul
        ((Quaternion.dot_comm unscaled scaled).trans (Quaternion.dot_scale guardSquare unscaled unscaled))).trans
        (Int.mul_assoc guardSquare guardSquare (unscaled.dot unscaled)).symm)
  have productEnergy : Eq (unscaled.dot unscaled) (m.mul (n.mul energy)) :=
    (Quaternion.dot_mul_right right.conj (start.mul commutator) (start.mul commutator)).trans
      (Eq.map₂ Int.mul (Quaternion.dot_conj right right)
        (Quaternion.dot_mul_left start commutator commutator))
  scaleEnergy.trans ((congrArg outer.mul productEnergy).trans
    ((Int.mul_assoc outer m (n.mul energy)).symm.trans
      (Int.mul_assoc (outer.mul m) n energy).symm))

/-- The same remainder gives both the two-coordinate displacement energy and
the isotropic sum of the three coordinate displacement energies. -/
public theorem registered_coordinate_normal_probe_energy (base : Quaternion) (guard : Int)
    (squaredNorm length : Nat) (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm)
    (closed : Eq (offset length) (offset Nat.zero)) :
    let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
    let right := wordProduct (normalFactors base guard squaredNorm offset) length
    let start := offsetNormal base guard (offset Nat.zero)
    let guardSquare := guard.mul guard
    let first : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
    let second : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
    let third : Quaternion := ⟨Int.zero, Int.zero, Int.zero, Int.one⟩
    let displacement := fun probe =>
      let input := start.mul probe
      (bilateral left right input).sub (Quaternion.scale (Int.ofNat right.normSq) input)
    let d₁ := displacement first
    let d₂ := displacement second
    let d₃ := displacement third
    let multiplier := ((guardSquare.mul guardSquare).mul (right.dot right)).mul (start.dot start)
    Exists (fun remainder =>
      And (Eq right ((Quaternion.scalar (scalarPower (doubledNorm squaredNorm) length)).add
        (Quaternion.scale guardSquare remainder)))
        (And
          (Eq ((d₁.dot d₁).add (d₂.dot d₂))
            (multiplier.mul ((Int.two.mul Int.two).mul
              (((remainder.x.mul remainder.x).add (remainder.y.mul remainder.y)).add
                (Int.two.mul (remainder.z.mul remainder.z))))))
          (Eq (((d₁.dot d₁).add (d₂.dot d₂)).add (d₃.dot d₃))
            (multiplier.mul (((Int.two.mul Int.two).mul Int.two).mul
              (((remainder.x.mul remainder.x).add (remainder.y.mul remainder.y)).add
                (remainder.z.mul remainder.z))))))) :=
  let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
  let right := wordProduct (normalFactors base guard squaredNorm offset) length
  let start := offsetNormal base guard (offset Nat.zero)
  let g := guard.mul guard
  let first : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
  let second : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
  let third : Quaternion := ⟨Int.zero, Int.zero, Int.zero, Int.one⟩
  let baseline := fun probe => Quaternion.scale (Int.ofNat right.normSq) (start.mul probe)
  let delta := fun probe => (bilateral left right (start.mul probe)).sub (baseline probe)
  let multiplier := ((g.mul g).mul (right.dot right)).mul (start.dot start)
  let energy := fun probe : Quaternion => probe.dot probe
  (registered_closed_normal_return base guard squaredNorm length offset norm closed).elim
    (fun remainder witness =>
      let comm := fun probe => (remainder.mul probe).sub (probe.mul remainder)
      let correction := fun probe => Quaternion.scale g ((start.mul (comm probe)).mul right.conj)
      have displacementForm (probe : Quaternion) : Eq (delta probe) (correction probe) :=
        (congrArg (fun q : Quaternion => q.sub (baseline probe)) (witness.right probe)).trans
          (translated_difference (baseline probe) (correction probe))
      have energyForm (probe : Quaternion) :
          Eq (energy (delta probe)) (multiplier.mul (energy (comm probe))) :=
        (Eq.map₂ Quaternion.dot (displacementForm probe) (displacementForm probe)).trans
          (correction_energy g start right (comm probe))
      let commPair := (energy (comm first)).add (energy (comm second))
      have pairForm : Eq ((energy (delta first)).add (energy (delta second)))
          (multiplier.mul commPair) :=
        (Eq.map₂ Int.add (energyForm first) (energyForm second)).trans
          (Int.mul_add multiplier (energy (comm first)) (energy (comm second))).symm
      have pairEnergy := pairForm.trans
        (congrArg multiplier.mul (coordinate_normal_probe_energy remainder))
      have traceEnergy := (Eq.map₂ Int.add pairForm (energyForm third)).trans
        ((Int.mul_add multiplier commPair (energy (comm third))).symm.trans
          (congrArg multiplier.mul (coordinate_normal_probe_trace_energy remainder)))
      Exists.intro remainder ⟨witness.left, ⟨pairEnergy, traceEnergy⟩⟩)

end D5.S3.Quantum.AURICOmega.CoordinateNormalProbeEnergy
