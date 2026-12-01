/- GID: D5/S3/PrimeForms/Crossing/IntegralShear
   generality: G
   mirror-B: D5/B/S3/PrimeForms/Crossing/IntegralShear
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The integral shear identifies the crossing form with the Eisenstein norm, fixes its discriminant at minus three, and transports witnesses in both directions. -/

module
prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial

noncomputable section
@[expose] public section
namespace D5.S3.PrimeForms.Crossing.IntegralShear

open Omega

def norm (x y : Int) : Int := (x.square.add (x.mul y)).add y.square

def crossing (t p q : Int) : Int :=
  (p.square.sub (((Int.two.mul t).add Int.one).mul p |>.mul q)).add
    (((t.square.add t).add Int.one).mul q.square)

def shear (t p q : Int) : Int := p.sub ((t.add Int.one).mul q)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add in
theorem shear_norm (t p q : Int) : Eq (crossing t p q) (norm (shear t p q) q) :=
  let vars := Polynomial.Variables.cons t (.cons p (.cons q (Polynomial.Variables.nil intRing)))
  let a := Polynomial.e0
  let b := Polynomial.e1
  let c := Polynomial.e2
  let u := b.sub ((a.add .one).mul c)
  Polynomial.prove intRing intRingLaws vars
    ((b.square.sub (((Polynomial.Expr.two.mul a).add .one).mul b |>.mul c)).add
      (((a.square.add a).add .one).mul c.square))
    ((u.square.add (u.mul c)).add c.square) Omega.rfl

/-- The linear and last coefficients of the monic form are -(2t+1) and t²+t+1. -/
def mixedMagnitude (t : Int) : Int := (Int.two.mul t).add Int.one
def lastCoefficient (t : Int) : Int := (t.square.add t).add Int.one

/-- The discriminant of a monic binary quadratic form with mixed magnitude b. -/
def formDiscriminant (b c : Int) : Int :=
  b.square.sub ((Int.ofNat Nat.one.succ.succ.succ).mul c)

/-- Discriminant minus three of the principal Eisenstein norm form. -/
def eisensteinDiscriminant : Int := Int.negSucc Nat.one.succ

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add in
theorem discriminant (t : Int) :
    Eq (formDiscriminant (mixedMagnitude t) (lastCoefficient t))
      eisensteinDiscriminant :=
  let vars := Polynomial.Variables.cons t (Polynomial.Variables.nil intRing)
  let a := Polynomial.e0
  let two := Polynomial.Expr.two
  Polynomial.prove intRing intRingLaws vars
    (((two.mul a).add .one).square.sub ((two.add two).mul ((a.square.add a).add .one)))
    ((two.add .one).neg) Omega.rfl

private theorem inverse_shear (t x y : Int) : Eq (shear t (x.add ((t.add Int.one).mul y)) y) x :=
  Int.add_sub_cancel x ((t.add Int.one).mul y)

theorem represents_iff (t n : Int) :
    Omega.Iff (Omega.Exists (fun p : Int => Omega.Exists (fun q : Int => Eq (crossing t p q) n)))
      (Omega.Exists (fun x : Int => Omega.Exists (fun y : Int => Eq (norm x y) n))) :=
  Omega.Iff.intro
    (fun h => h.elim (fun p hp => hp.elim (fun q eq =>
      Omega.Exists.intro (shear t p q) (Omega.Exists.intro q ((shear_norm t p q).symm.trans eq)))))
    (fun h => h.elim (fun x hx => hx.elim (fun y eq =>
      let p := x.add ((t.add Int.one).mul y)
      Omega.Exists.intro p (Omega.Exists.intro y ((shear_norm t p y).trans
        ((Omega.congrArg (fun z => norm z y) (inverse_shear t x y)).trans eq))))))

end D5.S3.PrimeForms.Crossing.IntegralShear
