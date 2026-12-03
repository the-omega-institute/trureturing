/- GID: D5/S3/Quantum/AURICOmega/ClosedNormalWordCongruence
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/ClosedNormalWordCongruence
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The first-order integer terms of a closed normal transport word cancel. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
import all OmegaMath.Algebra.Quaternion
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ClosedNormalWordCongruence

open Omega
open Omega.Quaternion.Polynomial

private def coordinatesAdd (a b : Coordinates) : Coordinates :=
  ⟨a.w.add b.w, a.x.add b.x, a.y.add b.y, a.z.add b.z⟩

private def coordinatesSub (a b : Coordinates) : Coordinates :=
  ⟨a.w.sub b.w, a.x.sub b.x, a.y.sub b.y, a.z.sub b.z⟩

private def inputs (a : Quaternion) (tail : Values) : Values :=
  .cons a.w (.cons a.x (.cons a.y (.cons a.z tail)))

private def four : Nat := Nat.zero.succ.succ.succ.succ

@[expose] public def offsetNormal (base : Quaternion) (guard : Int) (offset : Quaternion) : Quaternion :=
  base.add (Quaternion.scale guard offset)

/-- Integer spinor factor of a leg, with a common denominator cleared from its normals. -/
@[expose] public def legNumerator (squaredNorm : Nat) (start finish : Quaternion) : Quaternion :=
  (Quaternion.scalar (Int.ofNat squaredNorm)).add (finish.conj.mul start)

/-- Later legs multiply on the left. -/
@[expose] public def wordProduct (factors : Nat → Quaternion) (length : Nat) : Quaternion :=
  Nat.rec Quaternion.one (fun i q => (factors i).mul q) length

@[expose] public def scalarPower (coefficient : Int) (length : Nat) : Int :=
  Nat.rec Int.one (fun _ power => coefficient.mul power) length

@[expose] public def doubledNorm (squaredNorm : Nat) : Int :=
  (Int.ofNat squaredNorm).add (Int.ofNat squaredNorm)

private def prefixForm (coefficient guard power : Int) (difference remainder : Quaternion) :
    Quaternion :=
  ((Quaternion.scalar (coefficient.mul power)).add
    (Quaternion.scale (guard.mul power) difference)).add
    (Quaternion.scale (guard.mul guard) remainder)

private def edgeForm (coefficient guard : Int) (difference remainder : Quaternion) : Quaternion :=
  ((Quaternion.scalar coefficient).add (Quaternion.scale guard difference)).add
    (Quaternion.scale (guard.mul guard) remainder)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem edge_expand (base a b : Quaternion) (guard : Int) :
    let start := offsetNormal base guard a
    let finish := offsetNormal base guard b
    Eq (finish.conj.mul start)
      (((finish.conj.mul finish).add (Quaternion.scale guard
        ((base.conj.mul a).sub (base.conj.mul b)))).add
        (Quaternion.scale (guard.mul guard) (b.conj.mul (a.sub b)))) :=
  let values := inputs base (inputs a (inputs b (.cons guard .nil)))
  let baseVars := Coordinates.variables Nat.zero
  let leftOffset := Coordinates.variables four
  let rightOffset := Coordinates.variables (four.add four)
  let guardVar := Expr.var ((four.add four).add four)
  let start := coordinatesAdd baseVars (Coordinates.scale guardVar leftOffset)
  let finish := coordinatesAdd baseVars (Coordinates.scale guardVar rightOffset)
  let linear := coordinatesSub (baseVars.conj.mul leftOffset) (baseVars.conj.mul rightOffset)
  let quadratic := rightOffset.conj.mul (coordinatesSub leftOffset rightOffset)
  let lhs := finish.conj.mul start
  let rhs := coordinatesAdd (coordinatesAdd (finish.conj.mul finish) (Coordinates.scale guardVar linear))
    (Coordinates.scale (guardVar.mul guardVar) quadratic)
  Quaternion.ext (lhs.w.sound rhs.w values rfl) (lhs.x.sound rhs.x values rfl)
    (lhs.y.sound rhs.y values rfl) (lhs.z.sound rhs.z values rfl)

private theorem add_equal_scalars (constant guard : Int) (linear remainder : Quaternion) :
    Eq ((Quaternion.scalar constant).add (((Quaternion.scalar constant).add
      (Quaternion.scale guard linear)).add (Quaternion.scale (guard.mul guard) remainder)))
      (((Quaternion.scalar (constant.add constant)).add (Quaternion.scale guard linear)).add
        (Quaternion.scale (guard.mul guard) remainder)) :=
  have reassociate (s x y : Int) : Eq (s.add ((s.add x).add y)) (((s.add s).add x).add y) :=
    (Int.add_assoc s (s.add x) y).symm.trans
      (congrArg (fun z => z.add y) (Int.add_assoc s s x).symm)
  let g2 := guard.mul guard
  Quaternion.ext (reassociate constant (guard.mul linear.w) (g2.mul remainder.w))
    ((reassociate Int.zero (guard.mul linear.x) (g2.mul remainder.x)).trans
      (congrArg (fun s => (s.add (guard.mul linear.x)).add (g2.mul remainder.x)) (Int.add_zero Int.zero)))
    ((reassociate Int.zero (guard.mul linear.y) (g2.mul remainder.y)).trans
      (congrArg (fun s => (s.add (guard.mul linear.y)).add (g2.mul remainder.y)) (Int.add_zero Int.zero)))
    ((reassociate Int.zero (guard.mul linear.z) (g2.mul remainder.z)).trans
      (congrArg (fun s => (s.add (guard.mul linear.z)).add (g2.mul remainder.z)) (Int.add_zero Int.zero)))

private theorem leg_form (base a b : Quaternion) (guard : Int) (squaredNorm : Nat)
    (norm : Eq (offsetNormal base guard b).normSq squaredNorm) :
    Eq (legNumerator squaredNorm (offsetNormal base guard a) (offsetNormal base guard b))
      (edgeForm (doubledNorm squaredNorm) guard
        ((base.conj.mul a).sub (base.conj.mul b)) (b.conj.mul (a.sub b))) :=
  let finish := offsetNormal base guard b
  let linear := (base.conj.mul a).sub (base.conj.mul b)
  let quadratic := b.conj.mul (a.sub b)
  let normIdentity := finish.conj_mul_eq_normSq.trans (congrArg
    (fun n => Quaternion.scalar (Int.ofNat n)) norm)
  (congrArg (Quaternion.scalar (Int.ofNat squaredNorm)).add (edge_expand base a b guard)).trans
    ((congrArg (fun q => (Quaternion.scalar (Int.ofNat squaredNorm)).add
      ((q.add (Quaternion.scale guard linear)).add (Quaternion.scale (guard.mul guard) quadratic)))
      normIdentity).trans (add_equal_scalars (Int.ofNat squaredNorm) guard linear quadratic))

private def extendRemainder (coefficient guard power : Int)
    (linearStep linearPrefix quadratic remainder : Quaternion) : Quaternion :=
  let current := edgeForm coefficient guard linearStep quadratic
  (current.mul remainder).add (Quaternion.scale power
    ((linearStep.mul linearPrefix).add (quadratic.mul
      ((Quaternion.scalar coefficient).add (Quaternion.scale guard linearPrefix)))))

set_option allowUnsafeReducibility true in
set_option maxHeartbeats 1200000 in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem multiply_prefix (coefficient guard power : Int)
    (initial previous next quadratic remainder : Quaternion) :
    let linearStep := previous.sub next
    let linearPrefix := initial.sub previous
    Eq ((edgeForm coefficient guard linearStep quadratic).mul
        (prefixForm coefficient guard power linearPrefix remainder))
      (prefixForm coefficient guard (coefficient.mul power) (initial.sub next)
        (extendRemainder coefficient guard power linearStep linearPrefix quadratic remainder)) :=
  let values : Values := .cons coefficient (.cons guard (.cons power
    (inputs initial (inputs previous (inputs next (inputs quadratic (inputs remainder .nil)))))))
  let c := Expr.var Nat.zero
  let g := Expr.var Nat.zero.succ
  let p := Expr.var Nat.zero.succ.succ
  let afterScalars := Nat.zero.succ.succ.succ
  let initialVars := Coordinates.variables afterScalars
  let previousVars := Coordinates.variables (afterScalars.add four)
  let nextVars := Coordinates.variables ((afterScalars.add four).add four)
  let quadraticVars := Coordinates.variables (((afterScalars.add four).add four).add four)
  let remainderVars := Coordinates.variables ((((afterScalars.add four).add four).add four).add four)
  let linearStep := coordinatesSub previousVars nextVars
  let linearPrefix := coordinatesSub initialVars previousVars
  let guardSquare := g.mul g
  let edge := coordinatesAdd (coordinatesAdd (Coordinates.scalar c) (Coordinates.scale g linearStep))
    (Coordinates.scale guardSquare quadraticVars)
  let prefixVars := coordinatesAdd (coordinatesAdd (Coordinates.scalar (c.mul p))
    (Coordinates.scale (g.mul p) linearPrefix)) (Coordinates.scale guardSquare remainderVars)
  let nextRemainder := coordinatesAdd (edge.mul remainderVars) (Coordinates.scale p
    (coordinatesAdd (linearStep.mul linearPrefix)
      (quadraticVars.mul (coordinatesAdd (Coordinates.scalar c) (Coordinates.scale g linearPrefix)))))
  let nextPrefix := coordinatesAdd (coordinatesAdd (Coordinates.scalar (c.mul (c.mul p)))
    (Coordinates.scale (g.mul (c.mul p)) (coordinatesSub initialVars nextVars)))
    (Coordinates.scale guardSquare nextRemainder)
  let lhs := edge.mul prefixVars
  Quaternion.ext (lhs.w.sound nextPrefix.w values rfl) (lhs.x.sound nextPrefix.x values rfl)
    (lhs.y.sound nextPrefix.y values rfl) (lhs.z.sound nextPrefix.z values rfl)

private theorem initial_prefix (coefficient guard : Int) (linear remainder : Quaternion) :
    Eq ((edgeForm coefficient guard linear remainder).mul Quaternion.one)
      (prefixForm coefficient guard Int.one linear remainder) :=
  have edgeIdentity := (Quaternion.mul_scalar Int.one (edgeForm coefficient guard linear remainder)).trans
    (Quaternion.scale_one (edgeForm coefficient guard linear remainder))
  have samePrefix : Eq (prefixForm coefficient guard Int.one linear remainder)
      (edgeForm coefficient guard linear remainder) :=
    congrArg (fun p => p.add (Quaternion.scale (guard.mul guard) remainder))
      (Eq.map₂ Quaternion.add (congrArg Quaternion.scalar (Int.mul_one coefficient))
        (congrArg (fun k => Quaternion.scale k linear) (Int.mul_one guard)))
  edgeIdentity.trans samePrefix.symm

@[expose] public def normalFactors (base : Quaternion) (guard : Int) (squaredNorm : Nat)
    (offset : Nat → Quaternion) (i : Nat) : Quaternion :=
  legNumerator squaredNorm (offsetNormal base guard (offset i))
    (offsetNormal base guard (offset i.succ))

set_option maxHeartbeats 1200000 in
private theorem prefix_exists (base : Quaternion) (guard : Int) (squaredNorm length : Nat)
    (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm) :
    ∀ i, Nat.le i.succ length → Exists (fun remainder =>
      Eq (wordProduct (normalFactors base guard squaredNorm offset) i.succ)
        (prefixForm (doubledNorm squaredNorm) guard (scalarPower (doubledNorm squaredNorm) i)
          ((base.conj.mul (offset Nat.zero)).sub (base.conj.mul (offset i.succ))) remainder)) :=
  let coefficient := doubledNorm squaredNorm
  let factors := normalFactors base guard squaredNorm offset
  let affine := fun i => base.conj.mul (offset i)
  let quadratic := fun i => (offset i.succ).conj.mul ((offset i).sub (offset i.succ))
  Nat.rec (motive := fun i => Nat.le i.succ length → Exists (fun remainder =>
    Eq (wordProduct factors i.succ)
      (prefixForm coefficient guard (scalarPower coefficient i)
        ((affine Nat.zero).sub (affine i.succ)) remainder)))
    (fun bound => Exists.intro (quadratic Nat.zero)
      ((congrArg (fun q => q.mul Quaternion.one)
        (leg_form base (offset Nat.zero) (offset Nat.zero.succ) guard squaredNorm
          (norm Nat.zero.succ bound))).trans
        (initial_prefix coefficient guard ((affine Nat.zero).sub (affine Nat.zero.succ))
          (quadratic Nat.zero))))
    (fun i prior bound => (prior (Nat.le_of_succ_le bound)).elim (fun remainder prefixIdentity =>
      let power := scalarPower coefficient i
      let linearStep := (affine i.succ).sub (affine i.succ.succ)
      let linearPrefix := (affine Nat.zero).sub (affine i.succ)
      Exists.intro (extendRemainder coefficient guard power linearStep linearPrefix
        (quadratic i.succ) remainder)
        ((Eq.map₂ Quaternion.mul
          (leg_form base (offset i.succ) (offset i.succ.succ) guard squaredNorm
            (norm i.succ.succ bound)) prefixIdentity).trans
          (multiply_prefix coefficient guard power (affine Nat.zero) (affine i.succ)
            (affine i.succ.succ) (quadratic i.succ) remainder))))

private theorem add_scaled_zero (value : Quaternion) (scaleFactor : Int) :
    Eq (value.add (Quaternion.scale scaleFactor Quaternion.zero)) value :=
  have zeroScale := Int.mul_zero scaleFactor
  Quaternion.ext ((congrArg value.w.add zeroScale).trans (Int.add_zero value.w))
    ((congrArg value.x.add zeroScale).trans (Int.add_zero value.x))
    ((congrArg value.y.add zeroScale).trans (Int.add_zero value.y))
    ((congrArg value.z.add zeroScale).trans (Int.add_zero value.z))

private theorem forget_closed_difference (coefficient guard power : Int) (value remainder : Quaternion) :
    Eq (prefixForm coefficient guard power (value.sub value) remainder)
      ((Quaternion.scalar (coefficient.mul power)).add (Quaternion.scale (guard.mul guard) remainder)) :=
  have cancelled : Eq (value.sub value) Quaternion.zero :=
    Quaternion.ext (Int.sub_self value.w) (Int.sub_self value.x)
      (Int.sub_self value.y) (Int.sub_self value.z)
  (congrArg (fun difference => prefixForm coefficient guard power difference remainder) cancelled).trans
    (congrArg (fun q => q.add (Quaternion.scale (guard.mul guard) remainder))
      (add_scaled_zero (Quaternion.scalar (coefficient.mul power)) (guard.mul power)))

/-- If congruent integer normals all have the same norm, each closed word of their cleared spinor
factors differs from a scalar by an integer quaternion multiple of the guard squared. -/
public theorem closed_normal_word_congruence (base : Quaternion) (guard : Int)
    (squaredNorm length : Nat) (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm)
    (closed : Eq (offset length) (offset Nat.zero)) :
    Exists (fun remainder =>
      Eq (wordProduct (normalFactors base guard squaredNorm offset) length)
        ((Quaternion.scalar (scalarPower (doubledNorm squaredNorm) length)).add
          (Quaternion.scale (guard.mul guard) remainder))) :=
  let coefficient := doubledNorm squaredNorm
  let factors := normalFactors base guard squaredNorm offset
  let initial := base.conj.mul (offset Nat.zero)
  Nat.rec (motive := fun k =>
    (∀ i, Nat.le i k → Eq (offsetNormal base guard (offset i)).normSq squaredNorm) →
    Eq (offset k) (offset Nat.zero) → Exists (fun remainder =>
      Eq (wordProduct factors k) ((Quaternion.scalar (scalarPower coefficient k)).add
        (Quaternion.scale (guard.mul guard) remainder))))
    (fun _ _ => Exists.intro Quaternion.zero (add_scaled_zero Quaternion.one (guard.mul guard)).symm)
    (fun i _ sameNorm closes =>
      (prefix_exists base guard squaredNorm i.succ offset sameNorm i (Nat.le_refl _)).elim
        (fun remainder prefixIdentity =>
          let power := scalarPower coefficient i
          have endpoint := congrArg (fun last => prefixForm coefficient guard power
            (initial.sub (base.conj.mul last)) remainder) closes
          Exists.intro remainder (prefixIdentity.trans
            (endpoint.trans (forget_closed_difference coefficient guard power initial remainder)))))
    length norm closed

end D5.S3.Quantum.AURICOmega.ClosedNormalWordCongruence
