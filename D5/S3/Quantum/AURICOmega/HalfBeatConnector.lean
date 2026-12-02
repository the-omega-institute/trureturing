/- GID: D5/S3/Quantum/AURICOmega/HalfBeatConnector
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/HalfBeatConnector
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact rational projective half-beat connectors and a past-future involution. -/

module
prelude
public import OmegaMath.Ternion.Heap.Fidelity
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.HalfBeatConnector

open Omega Omega.Quaternion.Polynomial

public def halfI : Quaternion := ⟨Int.one, Int.one, Int.zero, Int.zero⟩
public def halfJ : Quaternion := ⟨Int.one, Int.zero, Int.one, Int.zero⟩
public def halfK : Quaternion := ⟨Int.one, Int.zero, Int.zero, Int.one⟩
public def endpoint : Quaternion := ⟨Int.one, Int.one, Int.one, Int.one⟩
public def normal : Quaternion := ⟨Int.one.neg, Int.one, Int.one, Int.one⟩

/-- Twice the orthogonal reflection normal to the displacement from 1 to
endpoint/2. It acts on the rational projective rays by an involution. -/
public def reflect (q : Quaternion) : Quaternion :=
  (Quaternion.scale Int.two q).add (Quaternion.scale (q.dot normal).neg normal)

private def cadd (a b : Coordinates) : Coordinates :=
  ⟨a.w.add b.w, a.x.add b.x, a.y.add b.y, a.z.add b.z⟩

private def eval (a : Coordinates) (v : Values) : Quaternion :=
  ⟨a.w.eval v, a.x.eval v, a.y.eval v, a.z.eval v⟩

private theorem sound (a b : Coordinates) (v : Values)
    (hw : Eq a.w.normalize b.w.normalize) (hx : Eq a.x.normalize b.x.normalize)
    (hy : Eq a.y.normalize b.y.normalize) (hz : Eq a.z.normalize b.z.normalize) :
    Eq (eval a v) (eval b v) :=
  Quaternion.ext (a.w.sound b.w v hw) (a.x.sound b.x v hx)
    (a.y.sound b.y v hy) (a.z.sound b.z v hz)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The two rational half-beat connector routes have the identical endpoint. -/
public theorem two_half_beat_closure :
    And (Eq (halfI.mul halfJ) endpoint) (Eq (halfJ.mul halfK) endpoint) :=
  And.intro rfl rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Exact Gram data of the four vertices. The four half-beat comparisons have
squared normalized overlap one half, from the displayed integer numerators. -/
public theorem half_beat_gram_data :
    let two := Int.two
    let four := two.mul two
    And (Eq (halfI.dot halfI) two) (And (Eq (halfJ.dot halfJ) two)
    (And (Eq (endpoint.dot endpoint) four)
    (And (Eq (Quaternion.one.dot halfI) Int.one) (And (Eq (Quaternion.one.dot halfJ) Int.one)
    (And (Eq (halfI.dot endpoint) two) (And (Eq (halfJ.dot endpoint) two)
    (And (Eq (Quaternion.one.dot endpoint) Int.one) (Eq (halfI.dot halfJ) Int.one)))))))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The homogeneous past-future reflection swaps the two endpoint rays and
fixes the two named half-beat rays. -/
public theorem reflect_anchors :
    And (Eq (reflect Quaternion.one) endpoint)
      (And (Eq (reflect endpoint) (Quaternion.scale (Int.two.mul Int.two) Quaternion.one))
        (And (Eq (reflect halfI) (Quaternion.scale Int.two halfI))
          (Eq (reflect halfJ) (Quaternion.scale Int.two halfJ)))) :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The reflection squared is four times the identity on any integer input. -/
public theorem reflect_twice (q : Quaternion) :
    Eq (reflect (reflect q)) (Quaternion.scale (Int.two.mul Int.two) q) :=
  let A := Coordinates.variables Nat.zero
  let B : Coordinates := ⟨.neg .one, .one, .one, .one⟩
  let Two := Expr.one.double
  let act := fun p : Coordinates => cadd (p.scale Two) (B.scale (p.dot B).neg)
  let v := Values.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))
  sound (act (act A)) (A.scale (Two.mul Two)) v rfl rfl rfl rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The homogeneous reflection multiplies every exact dot product by four. -/
public theorem reflect_dot (p q : Quaternion) :
    Eq ((reflect p).dot (reflect q)) ((Int.two.mul Int.two).mul (p.dot q)) :=
  let A := Coordinates.variables Nat.zero
  let C := Coordinates.variables Nat.zero.succ.succ.succ.succ
  let B : Coordinates := ⟨.neg .one, .one, .one, .one⟩
  let Two := Expr.one.double
  let act := fun a : Coordinates => cadd (a.scale Two) (B.scale (a.dot B).neg)
  let v := Values.cons p.w (.cons p.x (.cons p.y (.cons p.z
    (.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))))))
  ((act A).dot (act C)).sound ((Two.mul Two).mul (A.dot C)) v rfl

/-- The unnormalized reflected ray obtained by interchanging the radial and
scalar coordinates within the current imaginary meridian. -/
public def meridianReflect (q : Quaternion) : Quaternion :=
  ⟨(q.x.mul q.x).add ((q.y.mul q.y).add (q.z.mul q.z)),
    q.w.mul q.x, q.w.mul q.y, q.w.mul q.z⟩

public def imaginarySquare (q : Quaternion) : Int :=
  (q.x.mul q.x).add ((q.y.mul q.y).add (q.z.mul q.z))

private def meridianSquareExpr (q : Coordinates) : Expr :=
  (q.x.mul q.x).add ((q.y.mul q.y).add (q.z.mul q.z))

private def meridianReflectExpr (q : Coordinates) : Coordinates :=
  ⟨meridianSquareExpr q, q.w.mul q.x, q.w.mul q.y, q.w.mul q.z⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- On the open meridian the reflected ray returns to its original ray after
two applications. This polynomial identity also holds at both tip strata. -/
public theorem meridian_reflect_twice (q : Quaternion) :
    Eq (meridianReflect (meridianReflect q))
      (Quaternion.scale (q.w.mul (imaginarySquare q)) q) :=
  let A := Coordinates.variables Nat.zero
  let v := Values.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))
  sound (meridianReflectExpr (meridianReflectExpr A))
    (A.scale (A.w.mul (meridianSquareExpr A))) v rfl rfl rfl rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The direction's squared norm multiplies the projective squared norm.
This is the direction-dependent square-class law for the meridian reflection. -/
public theorem meridian_reflect_dot (q : Quaternion) :
    Eq ((meridianReflect q).dot (meridianReflect q))
      ((imaginarySquare q).mul (q.dot q)) :=
  let A := Coordinates.variables Nat.zero
  let v := Values.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))
  ((meridianReflectExpr A).dot (meridianReflectExpr A)).sound
    ((meridianSquareExpr A).mul (A.dot A)) v rfl

public def radialCross (a b c d : Int) : Int :=
  (a.mul b).mul ((c.add d).mul (c.add d))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem meridian_cross_factor (a b c d : Int) :
    Eq ((radialCross a b c d).sub (radialCross c d a b))
      (((a.mul d).sub (b.mul c)).mul ((b.mul d).sub (a.mul c))) :=
  let A := Coordinates.variables Nat.zero
  let cross := fun a b c d : Expr => (a.mul b).mul ((c.add d).mul (c.add d))
  let v := Values.cons a (.cons b (.cons c (.cons d .nil)))
  ((cross A.w A.x A.y A.z).sub (cross A.y A.z A.w A.x)).sound
    (((A.w.mul A.z).sub (A.x.mul A.y)).mul
      ((A.x.mul A.z).sub (A.w.mul A.y))) v rfl

/-- Equal radial invariants have exactly the two possible cross-multiplication
relations: equal squared radial ratios, or reciprocal squared radial ratios.
The geometric interpretation uses positive scalar and transverse squares. -/
public theorem radial_invariant_eq_iff (a b c d : Int) :
    Iff (Eq (radialCross a b c d) (radialCross c d a b))
      (Or (Eq (a.mul d) (b.mul c)) (Eq (b.mul d) (a.mul c))) :=
  Iff.intro
    (fun h =>
      have zero := (meridian_cross_factor a b c d).symm.trans (Int.sub_eq_zero.mpr h)
      (Int.mul_eq_zero.mp zero).elim
        (fun hz => Or.inl (Int.sub_eq_zero.mp hz))
        (fun hz => Or.inr (Int.sub_eq_zero.mp hz)))
    (fun h => Int.sub_eq_zero.mp ((meridian_cross_factor a b c d).trans
      (Int.mul_eq_zero.mpr (h.elim
        (fun he => Or.inl (Int.sub_eq_zero.mpr he))
        (fun he => Or.inr (Int.sub_eq_zero.mpr he))))))

public def imaginaryDot (p q : Quaternion) : Int :=
  (p.x.mul q.x).add ((p.y.mul q.y).add (p.z.mul q.z))

private def imaginaryDotExpr (p q : Coordinates) : Expr :=
  (p.x.mul q.x).add ((p.y.mul q.y).add (p.z.mul q.z))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The exact change in squared projective overlap under the nonlinear
meridian reflection, after clearing both direction factors. -/
public theorem meridian_reflect_gram_change (p q : Quaternion) :
    let b := imaginarySquare p
    let d := imaginarySquare q
    let z := imaginaryDot p q
    let ac := p.w.mul q.w
    Eq ((((meridianReflect p).dot (meridianReflect q)).mul
         ((meridianReflect p).dot (meridianReflect q))).sub
         ((b.mul d).mul ((p.dot q).mul (p.dot q))))
      (((b.mul d).sub (ac.mul ac)).mul ((b.mul d).sub (z.mul z))) :=
  let A := Coordinates.variables Nat.zero
  let C := Coordinates.variables Nat.zero.succ.succ.succ.succ
  let B := meridianSquareExpr A
  let D := meridianSquareExpr C
  let Z := imaginaryDotExpr A C
  let AC := A.w.mul C.w
  let reflDot := (meridianReflectExpr A).dot (meridianReflectExpr C)
  let origDot := A.dot C
  let v := Values.cons p.w (.cons p.x (.cons p.y (.cons p.z
    (.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))))))
  ((reflDot.mul reflDot).sub ((B.mul D).mul (origDot.mul origDot))).sound
    (((B.mul D).sub (AC.mul AC)).mul ((B.mul D).sub (Z.mul Z))) v rfl

/-- The existing ternary heap realizes the full meridian reflection after
selecting the imaginary component of the current input. -/
public def imaginaryPart (q : Quaternion) : Quaternion :=
  ⟨Int.zero, q.x, q.y, q.z⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem meridian_reflect_heap (q : Quaternion) :
    Eq (meridianReflect q) (Ternion.triad (imaginaryPart q) q Quaternion.one) :=
  let A := Coordinates.variables Nat.zero
  let B : Coordinates := ⟨Expr.zero, A.x, A.y, A.z⟩
  let E := Coordinates.scalar Expr.one
  let v := Values.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))
  sound (meridianReflectExpr A) ((B.mul A.conj).mul E) v rfl rfl rfl rfl

/-- Exact equality criterion for the squared dot after clearing the
meridian reflections' direction-dependent normalization. -/
public theorem meridian_reflect_gram_eq_iff (p q : Quaternion) :
    let h := (imaginarySquare p).mul (imaginarySquare q)
    let a := p.w.mul q.w
    let z := imaginaryDot p q
    let l := (meridianReflect p).dot (meridianReflect q)
    let k := p.dot q
    Iff (Eq (l.mul l) (h.mul (k.mul k)))
      (Or (Eq h (a.mul a)) (Eq h (z.mul z))) :=
  let h := (imaginarySquare p).mul (imaginarySquare q)
  let a := p.w.mul q.w
  let z := imaginaryDot p q
  let l := (meridianReflect p).dot (meridianReflect q)
  let k := p.dot q
  Iff.intro
    (fun eq =>
      have zero := (meridian_reflect_gram_change p q).symm.trans (Int.sub_eq_zero.mpr eq)
      (Int.mul_eq_zero.mp zero).elim
        (fun e => Or.inl (Int.sub_eq_zero.mp e))
        (fun e => Or.inr (Int.sub_eq_zero.mp e)))
    (fun eq => Int.sub_eq_zero.mp ((meridian_reflect_gram_change p q).trans
      (Int.mul_eq_zero.mpr (eq.elim
        (fun e => Or.inl (Int.sub_eq_zero.mpr e))
        (fun e => Or.inr (Int.sub_eq_zero.mpr e))))))

/-- On the ordinary chart the glued reflection is an involution of exact
rational rays, using the pinned Omega ray relation. -/
public theorem meridian_reflect_ray_twice (q : Quaternion)
    (ha : Not (Eq q.w Int.zero)) (hb : Not (Eq (imaginarySquare q) Int.zero)) :
    Ternion.RayEquiv (meridianReflect (meridianReflect q)) q :=
  have hq : q.Nonzero := fun e => ha e.left
  Eq.subst (motive := fun p => Ternion.RayEquiv p q)
    (meridian_reflect_twice q).symm
    (Ternion.ray_scale q hq (q.w.mul (imaginarySquare q)) (Int.mul_ne_zero ha hb))

/-- The exact equality criterion for the pinned normalized projective fidelity
of two ordinary meridian-reflected rays. -/
public theorem meridian_reflect_kappa_iff (p q : Quaternion)
    (hp : p.Nonzero) (hq : q.Nonzero)
    (hb : Not (Eq (imaginarySquare p) Int.zero))
    (hd : Not (Eq (imaginarySquare q) Int.zero)) :
    let H := (imaginarySquare p).mul (imaginarySquare q)
    let A := p.w.mul q.w
    let Z := imaginaryDot p q
    Iff (IntRatio.Equivalent (Ternion.kappa (meridianReflect p) (meridianReflect q))
      (Ternion.kappa p q)) (Or (Eq H (A.mul A)) (Eq H (Z.mul Z))) :=
  let P := meridianReflect p
  let Q := meridianReflect q
  let B := imaginarySquare p
  let D := imaginarySquare q
  let H := B.mul D
  let A := p.w.mul q.w
  let Z := imaginaryDot p q
  let K := p.dot q
  let L := P.dot Q
  let d := p.normSq.mul q.normSq
  let d' := P.normSq.mul Q.normSq
  have hp' : P.Nonzero := fun h => hb h.left
  have hq' : Q.Nonzero := fun h => hd h.left
  have hden : Not (Eq d Nat.zero) := Ternion.nat_mul_ne_zero (Quaternion.normSq_ne_zero hp) (Quaternion.normSq_ne_zero hq)
  have hden' : Not (Eq d' Nat.zero) := Ternion.nat_mul_ne_zero (Quaternion.normSq_ne_zero hp') (Quaternion.normSq_ne_zero hq')
  have hcastP : Eq (Int.ofNat P.normSq) (B.mul (Int.ofNat p.normSq)) :=
    P.normSq_cast.trans ((meridian_reflect_dot p).trans
      (congrArg B.mul p.normSq_cast.symm))
  have hcastQ : Eq (Int.ofNat Q.normSq) (D.mul (Int.ofNat q.normSq)) :=
    Q.normSq_cast.trans ((meridian_reflect_dot q).trans
      (congrArg D.mul q.normSq_cast.symm))
  have castDen : Eq (Int.ofNat d') (H.mul (Int.ofNat d)) :=
    (Int.ofNat_mul_ofNat P.normSq Q.normSq).symm.trans
      ((Eq.map₂ Int.mul hcastP hcastQ).trans
        ((Int.mul_mul_mul_comm B (Int.ofNat p.normSq) D (Int.ofNat q.normSq)).trans
          (congrArg H.mul (Int.ofNat_mul_ofNat p.normSq q.normSq))))
  have reorder : Eq ((K.mul K).mul (Int.ofNat d')) ((H.mul (K.mul K)).mul (Int.ofNat d)) :=
    (congrArg (K.mul K).mul castDen).trans
      ((Int.mul_assoc (K.mul K) H (Int.ofNat d)).symm.trans
        (congrArg (fun x => x.mul (Int.ofNat d)) (Int.mul_comm (K.mul K) H)))
  have cross := IntRatio.value_cross_iff (L.mul L) (K.mul K) d' d hden' hden
  have criterion := meridian_reflect_gram_eq_iff p q
  Iff.intro
    (fun h => criterion.mp (Int.eq_of_mul_eq_mul_right
      (fun e => hden (Int.ofNat_inj.mp e)) ((cross.mp h).trans reorder)))
    (fun h => cross.mpr ((congrArg (fun x => x.mul (Int.ofNat d)) (criterion.mpr h)).trans reorder.symm))

end D5.S3.Quantum.AURICOmega.HalfBeatConnector
