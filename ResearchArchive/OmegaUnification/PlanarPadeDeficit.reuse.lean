/- GID: D5/S3/Quantum/AURICOmega/PlanarPadeDeficit
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/PlanarPadeDeficit
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact projective fidelity loss for the two rational Padé lifts. -/

module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Basic
public import OmegaMath.Ternion.Heap
import OmegaMath.Projective.Circle.Identity

noncomputable section

namespace D5.S3.Quantum.AURICOmega.PlanarPadeDeficit

open Omega Omega.Quaternion.Polynomial

private def embedPlane (a : Projective.Circle.Coordinates) : Quaternion :=
  Quaternion.mk a.q a.p Int.zero Int.zero

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem embed_plane_mul (a b : Projective.Circle.Coordinates) :
    Eq ((embedPlane a).mul (embedPlane b)) (embedPlane (a.mul b)) :=
  let i := Nat.zero
  let A := Expr.var i
  let B := Expr.var i.succ
  let C := Expr.var i.succ.succ
  let D := Expr.var i.succ.succ.succ
  let lhs := (Coordinates.mk A B Expr.zero Expr.zero).mul
    (Coordinates.mk C D Expr.zero Expr.zero)
  let rhs := Coordinates.mk ((A.mul C).sub (B.mul D))
    ((B.mul C).add (A.mul D)) Expr.zero Expr.zero
  let values := Values.cons a.q (.cons a.p (.cons b.q (.cons b.p .nil)))
  Quaternion.ext (lhs.w.sound rhs.w values rfl) (lhs.x.sound rhs.x values rfl)
    (lhs.y.sound rhs.y values rfl) (lhs.z.sound rhs.z values rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem embed_plane_square (a b : Int) :
    let z := Projective.Circle.Coordinates.mk b a
    Eq (embedPlane (z.mul z)) (PythSpinor.liftNum a b Int.zero Int.zero) :=
  let A := Expr.var Nat.zero
  let B := Expr.var Nat.zero.succ
  let k := Expr.one.double.mul A
  let values := Values.cons a (.cons b .nil)
  Quaternion.ext
    ((A.sq.sub B.sq).sound (A.sq.sub (B.sq.add (Expr.zero.sq.add Expr.zero.sq))) values rfl)
    (((B.mul A).add (A.mul B)).sound (k.mul B) values rfl)
    (Expr.zero.sound (k.mul Expr.zero) values rfl)
    (Expr.zero.sound (k.mul Expr.zero) values rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem lift_plane_neg (a b : Int) :
    Eq (PythSpinor.liftNum a b.neg Int.zero Int.zero)
      (PythSpinor.liftNum a b Int.zero Int.zero).conj :=
  let A := Expr.var Nat.zero
  let B := Expr.var Nat.zero.succ
  let lift := fun (x y : Expr) =>
    let k := Expr.one.double.mul x
    Coordinates.mk (x.sq.sub (y.sq.add (Expr.zero.sq.add Expr.zero.sq)))
      (k.mul y) (k.mul Expr.zero) (k.mul Expr.zero)
  let lhs := lift A B.neg
  let rhs := (lift A B).conj
  let values := Values.cons a (.cons b .nil)
  Quaternion.ext (lhs.w.sound rhs.w values rfl) (lhs.x.sound rhs.x values rfl)
    (lhs.y.sound rhs.y values rfl) (lhs.z.sound rhs.z values rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem planar_liftNum_conj_mul (a b c d : Int) :
    Eq ((PythSpinor.liftNum a b Int.zero Int.zero).conj.mul
      (PythSpinor.liftNum c d Int.zero Int.zero))
      (PythSpinor.liftNum ((a.mul c).add (b.mul d))
        ((a.mul d).sub (b.mul c)) Int.zero Int.zero) :=
  let A := Projective.Circle.Coordinates.mk b.neg a
  let B := Projective.Circle.Coordinates.mk d c
  let s := (a.mul c).add (b.mul d)
  let t := (a.mul d).sub (b.mul c)
  let R := Projective.Circle.Coordinates.mk t s
  have lhsA := (embed_plane_square a b.neg).trans (lift_plane_neg a b)
  have lhsB := embed_plane_square c d
  have hrelative : Eq (A.mul B) R :=
    let i := Nat.zero
    let W := Expr.var i
    let X := Expr.var i.succ
    let Y := Expr.var i.succ.succ
    let Z := Expr.var i.succ.succ.succ
    let values := Values.cons a (.cons b (.cons c (.cons d .nil)))
    Eq.map₂ Projective.Circle.Coordinates.mk
      (((X.neg.mul Y).add (W.mul Z)).sound ((W.mul Z).sub (X.mul Y)) values rfl)
      (((W.mul Y).sub (X.neg.mul Z)).sound ((W.mul Y).add (X.mul Z)) values rfl)
  (Eq.map₂ Quaternion.mul lhsA.symm lhsB.symm).trans
    ((embed_plane_mul (A.mul A) (B.mul B)).trans
      ((congrArg embedPlane (Projective.Circle.Coordinates.mul_square A B).symm).trans
        ((congrArg (fun q : Projective.Circle.Coordinates => embedPlane (q.mul q)) hrelative).trans
          (embed_plane_square s t))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem planar_lift_imaginary_sq (s t : Int) :
    let R := PythSpinor.liftNum s t Int.zero Int.zero
    Eq (((Int.square R.x).add (Int.square R.y)).add (Int.square R.z))
      (Int.square ((Int.two.mul s).mul t)) :=
  let S := Expr.var Nat.zero
  let T := Expr.var Nat.zero.succ
  let k := Expr.one.double.mul S
  let x := (k.mul T).sq
  let z := (k.mul Expr.zero).sq
  ((x.add z).add z).sound x (Values.cons s (.cons t .nil)) rfl

/-- For nonzero planar seeds, their projective comparison loss equals the
squared imaginary coordinate of the relative lift divided by its squared norm. -/
public theorem planar_phi_projective_deficit (a b c d : Int)
    (hab : (Quaternion.mk a b Int.zero Int.zero).Nonzero)
    (hcd : (Quaternion.mk c d Int.zero Int.zero).Nonzero) :
    let p := PythSpinor.Phi a b Int.zero Int.zero hab
    let q := PythSpinor.Phi c d Int.zero Int.zero hcd
    let s := (a.mul c).add (b.mul d)
    let t := (a.mul d).sub (b.mul c)
    let r := PythSpinor.liftRadius s t Int.zero Int.zero
    IntRatio.Equivalent ((IntRatio.ofInt Int.one).sub (PythSpinor.kappa_proj p q))
      (IntRatio.value (Int.square ((Int.two.mul s).mul t)) (r.mul r)) :=
  let p := PythSpinor.Phi a b Int.zero Int.zero hab
  let q := PythSpinor.Phi c d Int.zero Int.zero hcd
  let P := p.num
  let Q := q.num
  let s := (a.mul c).add (b.mul d)
  let t := (a.mul d).sub (b.mul c)
  let R := PythSpinor.liftNum s t Int.zero Int.zero
  let r := PythSpinor.liftRadius s t Int.zero Int.zero
  let den := P.normSq.mul Q.normSq
  let n := Int.square (P.dot Q)
  let imagSq := fun u : Quaternion =>
    ((Int.square u.x).add (Int.square u.y)).add (Int.square u.z)
  have hrelative : Eq (P.conj.mul Q) R :=
    (Eq.map₂ (fun x y : Quaternion => x.conj.mul y)
      (PythSpinor.phi_coordinates a b Int.zero Int.zero hab).left
      (PythSpinor.phi_coordinates c d Int.zero Int.zero hcd).left).trans
      (planar_liftNum_conj_mul a b c d)
  have hden : Not (Eq den Nat.zero) :=
    Ternion.nat_mul_ne_zero (Quaternion.normSq_ne_zero p.nonzero)
      (Quaternion.normSq_ne_zero q.nonzero)
  have hnorm : Eq (P.conj.mul Q).normSq den :=
    (Quaternion.normSq_mul P.conj Q).trans
      (congrArg (fun k : Nat => k.mul Q.normSq) (Quaternion.normSq_conj P))
  have hden_eq : Eq den (r.mul r) :=
    hnorm.symm.trans ((congrArg Quaternion.normSq hrelative).trans
      (PythSpinor.lift_normSq s t Int.zero Int.zero))
  have hcast : Eq (Int.ofNat den) ((P.dot P).mul (Q.dot Q)) :=
    Eq.map₂ Int.mul (Quaternion.normSq_cast P) (Quaternion.normSq_cast Q)
  have hnum : Eq ((Int.ofNat den).sub n) (Int.square ((Int.two.mul s).mul t)) :=
    (congrArg (fun u : Int => u.sub n) hcast).trans
      ((Quaternion.gramDet_eq_imaginary_squares P Q).trans
        ((congrArg imagSq hrelative).trans (planar_lift_imaginary_sq s t)))
  have hneg : Eq ((IntRatio.value n den).neg) (IntRatio.value n.neg den) :=
    Nat.rec (motive := fun k =>
      Eq ((IntRatio.value n k).neg) (IntRatio.value n.neg k))
      rfl (fun _ _ => rfl) den
  have hadd : IntRatio.Equivalent
      ((IntRatio.value (Int.ofNat den) den).sub (IntRatio.value n den))
      (IntRatio.value ((Int.ofNat den).sub n) den) :=
    Eq.subst (motive := fun v => IntRatio.Equivalent
      ((IntRatio.value (Int.ofNat den) den).add v)
      (IntRatio.value ((Int.ofNat den).sub n) den))
      hneg.symm (IntRatio.value_add_same (Int.ofNat den) n.neg den)
  have hfrac : IntRatio.Equivalent
      ((IntRatio.ofInt Int.one).sub (IntRatio.value n den))
      (IntRatio.value ((Int.ofNat den).sub n) den) :=
    (IntRatio.sub_congr (IntRatio.value_self den hden).symm
      (IntRatio.equivalent_refl (IntRatio.value n den))).trans hadd
  Eq.subst (motive := fun v => IntRatio.Equivalent
    ((IntRatio.ofInt Int.one).sub (PythSpinor.kappa_proj p q)) v)
    (Eq.map₂ IntRatio.value hnum hden_eq) hfrac

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem pade_relative_coordinates (m n : Int) :
    let six := Int.two.mul (Int.two.add Int.one)
    let a := Int.two.mul n
    let c := ((Int.two.mul six).mul (Int.square n)).sub (Int.square m)
    let d := (six.mul m).mul n
    And (Eq ((a.mul c).add (m.mul d))
        (((Int.two.mul Int.two).mul n).mul ((six.mul (Int.square n)).add (Int.square m))))
      (Eq ((a.mul d).sub (m.mul c)) ((Int.square m).mul m)) :=
  let M := Expr.var Nat.zero
  let N := Expr.var Nat.zero.succ
  let two := Expr.one.double
  let six := two.mul (two.add Expr.one)
  let A := two.mul N
  let C := ((two.mul six).mul N.sq).sub M.sq
  let D := (six.mul M).mul N
  let values := Values.cons m (.cons n .nil)
  And.intro
    (((A.mul C).add (M.mul D)).sound
      (((two.mul two).mul N).mul ((six.mul N.sq).add M.sq)) values rfl)
    (((A.mul D).sub (M.mul C)).sound (M.sq.mul M) values rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem pade_seeds_nonzero (m : Int) (nPred : Nat) :
    let n := Int.ofNat nPred.succ
    let six := Int.two.mul (Int.two.add Int.one)
    And (Quaternion.mk (Int.two.mul n) m Int.zero Int.zero).Nonzero
      (Quaternion.mk (((Int.two.mul six).mul (Int.square n)).sub (Int.square m))
        ((six.mul m).mul n) Int.zero Int.zero).Nonzero :=
  let n := Int.ofNat nPred.succ
  let six := Int.two.mul (Int.two.add Int.one)
  let twelve := Int.two.mul six
  have hn : Not (Eq n Int.zero) := Int.ofNat_succ_ne_zero nPred
  have htwo : Not (Eq Int.two Int.zero) := Int.ofNat_succ_ne_zero Nat.one
  have hsix : Not (Eq six Int.zero) := Int.ofNat_succ_ne_zero Nat.zero.succ.succ.succ.succ.succ
  have htwelve : Not (Eq twelve Int.zero) := Int.mul_ne_zero htwo hsix
  And.intro (fun h => Int.mul_ne_zero htwo hn h.left) (fun h =>
    have hm : Eq m Int.zero := (Int.mul_eq_zero.mp h.right.left).elim
      (fun e => (Int.mul_eq_zero.mp e).elim (fun e => False.elim (hsix e)) (fun e => e))
      (fun e => False.elim (hn e))
    have hc : Eq ((twelve.mul (Int.square n)).sub (Int.square m))
        (twelve.mul (Int.square n)) :=
      (congrArg (fun v : Int => (twelve.mul (Int.square n)).sub (Int.square v)) hm).trans
        (Int.sub_zero (twelve.mul (Int.square n)))
    Int.mul_ne_zero htwelve (Int.mul_ne_zero hn hn) (hc.symm.trans h.left))

/-- For a rational input m/(nPred+1), the first two diagonal Padé lifts have
an exact projective loss with relative seed coordinates 4n(6n²+m²) and m³. -/
public theorem pade_one_two_projective_deficit (m : Int) (nPred : Nat) :
    let n := Int.ofNat nPred.succ
    let six := Int.two.mul (Int.two.add Int.one)
    let p := PythSpinor.liftNum (Int.two.mul n) m Int.zero Int.zero
    let q := PythSpinor.liftNum (((Int.two.mul six).mul (Int.square n)).sub (Int.square m))
      ((six.mul m).mul n) Int.zero Int.zero
    let s := ((Int.two.mul Int.two).mul n).mul ((six.mul (Int.square n)).add (Int.square m))
    let t := (Int.square m).mul m
    let r := PythSpinor.liftRadius s t Int.zero Int.zero
    IntRatio.Equivalent ((IntRatio.ofInt Int.one).sub (Ternion.kappa p q))
      (IntRatio.value (Int.square ((Int.two.mul s).mul t)) (r.mul r)) :=
  let n := Int.ofNat nPred.succ
  let six := Int.two.mul (Int.two.add Int.one)
  let a := Int.two.mul n
  let c := ((Int.two.mul six).mul (Int.square n)).sub (Int.square m)
  let d := (six.mul m).mul n
  let s := ((Int.two.mul Int.two).mul n).mul ((six.mul (Int.square n)).add (Int.square m))
  let t := (Int.square m).mul m
  let p := PythSpinor.liftNum a m Int.zero Int.zero
  let q := PythSpinor.liftNum c d Int.zero Int.zero
  let h := pade_seeds_nonzero m nPred
  let P := PythSpinor.Phi a m Int.zero Int.zero h.left
  let Q := PythSpinor.Phi c d Int.zero Int.zero h.right
  let result := fun x y : Int =>
    let r := PythSpinor.liftRadius x y Int.zero Int.zero
    IntRatio.value (Int.square ((Int.two.mul x).mul y)) (r.mul r)
  have actual : Eq (PythSpinor.kappa_proj P Q) (Ternion.kappa p q) :=
    Eq.map₂ Ternion.kappa (PythSpinor.phi_coordinates a m Int.zero Int.zero h.left).left
      (PythSpinor.phi_coordinates c d Int.zero Int.zero h.right).left
  have seeds := pade_relative_coordinates m n
  have fraction : Eq (result ((a.mul c).add (m.mul d)) ((a.mul d).sub (m.mul c)))
      (result s t) := Eq.map₂ result seeds.left seeds.right
  Eq.subst (motive := fun value => IntRatio.Equivalent
    ((IntRatio.ofInt Int.one).sub (Ternion.kappa p q)) value) fraction
    (Eq.subst (motive := fun k => IntRatio.Equivalent ((IntRatio.ofInt Int.one).sub k)
      (result ((a.mul c).add (m.mul d)) ((a.mul d).sub (m.mul c)))) actual
      (planar_phi_projective_deficit a m c d h.left h.right))

private theorem nonneg_add_ne_zero {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b)
    (h : Not (Eq a Int.zero)) : Not (Eq (a.add b) Int.zero) :=
  Int.NonNeg.rec (motive := fun a _ => Not (Eq a Int.zero) → Not (Eq (a.add b) Int.zero))
    (fun m => Int.NonNeg.rec
      (motive := fun b _ => Not (Eq (Int.ofNat m) Int.zero) →
        Not (Eq ((Int.ofNat m).add b) Int.zero))
      (fun _ hm e => hm (congrArg Int.ofNat
        (Nat.eq_zero_of_add_eq_zero (Int.ofNat_inj.mp e)).left)) hb) ha h

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem pade_relative_scalar_ne_zero (m : Int) (nPred : Nat) :
    let n := Int.ofNat nPred.succ
    let six := Int.two.mul (Int.two.add Int.one)
    Not (Eq (((Int.two.mul Int.two).mul n).mul
      ((six.mul (Int.square n)).add (Int.square m))) Int.zero) :=
  let n := Int.ofNat nPred.succ
  let six := Int.two.mul (Int.two.add Int.one)
  have hn := Int.ofNat_succ_ne_zero nPred
  have htwo : Not (Eq Int.two Int.zero) := Int.ofNat_succ_ne_zero Nat.one
  have hsix : Not (Eq six Int.zero) := Int.ofNat_succ_ne_zero Nat.zero.succ.succ.succ.succ.succ
  have hfirst : Int.NonNeg (six.mul (Int.square n)) :=
    Int.nonneg_mul (Int.NonNeg.mk Nat.zero.succ.succ.succ.succ.succ.succ) (Int.square_nonneg n)
  have hsum := nonneg_add_ne_zero hfirst (Int.square_nonneg m)
    (Int.mul_ne_zero hsix (Int.mul_ne_zero hn hn))
  Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero htwo htwo) hn) hsum

/-- With a positive denominator, the exact first-to-second Padé projective
loss vanishes precisely at the zero angular input. -/
public theorem pade_one_two_deficit_zero_iff (m : Int) (nPred : Nat) :
    let n := Int.ofNat nPred.succ
    let six := Int.two.mul (Int.two.add Int.one)
    let p := PythSpinor.liftNum (Int.two.mul n) m Int.zero Int.zero
    let q := PythSpinor.liftNum (((Int.two.mul six).mul (Int.square n)).sub (Int.square m))
      ((six.mul m).mul n) Int.zero Int.zero
    Iff (IntRatio.Equivalent ((IntRatio.ofInt Int.one).sub (Ternion.kappa p q))
      (IntRatio.ofInt Int.zero)) (Eq m Int.zero) :=
  let n := Int.ofNat nPred.succ
  let six := Int.two.mul (Int.two.add Int.one)
  let s := ((Int.two.mul Int.two).mul n).mul ((six.mul (Int.square n)).add (Int.square m))
  let t := (Int.square m).mul m
  let num := Int.square ((Int.two.mul s).mul t)
  let radius := PythSpinor.liftRadius s t Int.zero Int.zero
  let den := radius.mul radius
  have hs := pade_relative_scalar_ne_zero m nPred
  have htwo : Not (Eq Int.two Int.zero) := Int.ofNat_succ_ne_zero Nat.one
  have hr := PythSpinor.lift_radius_ne_zero s t Int.zero Int.zero (fun e => hs e.left)
  have hd := Ternion.nat_mul_ne_zero hr hr
  let actual := pade_one_two_projective_deficit m nPred
  let zero := IntRatio.value_zero den hd
  Iff.intro
    (fun h =>
      have hzero : IntRatio.Equivalent (IntRatio.value num den) (IntRatio.value Int.zero den) :=
        actual.symm.trans (h.trans zero.symm)
      have eq := (IntRatio.value_cross_iff num Int.zero den den hd hd).mp hzero
      have hnzero : Not (Eq (Int.ofNat den) Int.zero) := fun e => hd (Int.ofNat_inj.mp e)
      have hnum : Eq num Int.zero := Int.eq_of_mul_eq_mul_right hnzero eq
      have hx : Eq ((Int.two.mul s).mul t) Int.zero :=
        (Int.mul_eq_zero.mp hnum).elim (fun e => e) (fun e => e)
      have ht : Eq t Int.zero := (Int.mul_eq_zero.mp hx).elim
        (fun e => False.elim (Int.mul_ne_zero htwo hs e)) (fun e => e)
      (Int.mul_eq_zero.mp ht).elim
        (fun e => (Int.mul_eq_zero.mp e).elim (fun e => e) (fun e => e)) (fun e => e))
    (fun h =>
      have ht : Eq t Int.zero := (congrArg (fun v : Int => (Int.square v).mul v) h).trans
        (Int.mul_zero (Int.square Int.zero))
      have hx : Eq ((Int.two.mul s).mul t) Int.zero :=
        (congrArg (fun v : Int => (Int.two.mul s).mul v) ht).trans (Int.mul_zero (Int.two.mul s))
      have hnum : Eq num Int.zero := (congrArg Int.square hx).trans (Int.mul_zero Int.zero)
      actual.trans (Eq.subst (motive := fun x => IntRatio.Equivalent
        (IntRatio.value x den) (IntRatio.ofInt Int.zero)) hnum.symm zero))

end D5.S3.Quantum.AURICOmega.PlanarPadeDeficit
