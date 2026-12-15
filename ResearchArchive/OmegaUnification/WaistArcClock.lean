/- GID: D5/S3/Quantum/AURICOmega/WaistArcClock
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/WaistArcClock
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact homogeneous waist turn and the rational logarithmic overlap coefficient. -/

module
prelude
public import OmegaMath.Ternion.Heap.Fidelity
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.WaistArcClock

open Omega Omega.Quaternion.Polynomial

public def waistSpinor (a b c : Int) : Quaternion := ⟨a,b,c,Int.zero⟩
public def waistConnector (d t : Int) : Quaternion := ⟨d,Int.zero,Int.zero,t⟩
public def waistTurn (d t : Int) (q : Quaternion) : Quaternion :=
  ((waistConnector d t).mul q).mul (waistConnector d t).conj

private def value (a b c d t : Int) : Values :=
  Values.cons a (.cons b (.cons c (.cons d (.cons t .nil))))

private def waist (v : Coordinates) : Coordinates := ⟨v.w,v.x,v.y,Expr.zero⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The exact overlap deviation of the raw conjugation from d² times the
input norm is t² times the waist defect. -/
public theorem waist_turn_overlap_defect (a b c d t : Int) :
    let q := waistSpinor a b c
    Eq ((q.dot (waistTurn d t q)).sub ((d.mul d).mul (q.dot q)))
      ((t.mul t).mul ((a.mul a).sub ((b.mul b).add (c.mul c)))) :=
  let A := Coordinates.variables Nat.zero
  let T := Expr.var Nat.zero.succ.succ.succ.succ
  let q := waist A
  let C : Coordinates := ⟨A.z,Expr.zero,Expr.zero,T⟩
  let r := (C.mul q).mul C.conj
  ((q.dot r).sub ((A.z.mul A.z).mul (q.dot q))).sound
    ((T.mul T).mul ((A.w.mul A.w).sub ((A.x.mul A.x).add (A.y.mul A.y))))
    (value a b c d t) rfl

/-- On the exact waist, the raw dot is d² times the original squared norm. -/
public theorem waist_turn_overlap (a b c d t : Int)
    (h : Eq (a.mul a) ((b.mul b).add (c.mul c))) :
    let q := waistSpinor a b c
    Eq (q.dot (waistTurn d t q)) ((d.mul d).mul (q.dot q)) :=
  Int.sub_eq_zero.mp ((waist_turn_overlap_defect a b c d t).trans
    ((congrArg (t.mul t).mul (Int.sub_eq_zero.mpr h)).trans (Int.mul_zero (t.mul t))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The homogeneous turn scales the squared norm by (d²+t²)². -/
public theorem waist_turn_norm_dot (a b c d t : Int) :
    let q := waistSpinor a b c
    let N := (d.mul d).add (t.mul t)
    Eq ((waistTurn d t q).dot (waistTurn d t q)) ((N.mul N).mul (q.dot q)) :=
  let A := Coordinates.variables Nat.zero
  let T := Expr.var Nat.zero.succ.succ.succ.succ
  let q := waist A
  let C : Coordinates := ⟨A.z,Expr.zero,Expr.zero,T⟩
  let r := (C.mul q).mul C.conj
  let N := (A.z.mul A.z).add (T.mul T)
  (r.dot r).sound ((N.mul N).mul (q.dot q)) (value a b c d t) rfl

/-- Exact natural squared norm of an arbitrary conjugation numerator. -/
public theorem waist_turn_norm_sq (d t : Int) (q : Quaternion) :
    let k := (waistConnector d t).normSq
    Eq (waistTurn d t q).normSq ((k.mul k).mul q.normSq) :=
  let u := waistConnector d t
  let k := u.normSq
  let s := q.normSq
  (Quaternion.normSq_mul (u.mul q) u.conj).trans
    ((Eq.map₂ Nat.mul (Quaternion.normSq_mul u q) (Quaternion.normSq_conj u)).trans
      ((Nat.mul_assoc k s k).trans
        ((congrArg k.mul (Nat.mul_comm s k)).trans (Nat.mul_assoc k k s).symm)))

/-- The exact signed normalized overlap of the rational turn equals the
waist clock coefficient precisely on the waist, when the turn is nontrivial. -/
public theorem waist_turn_signed_overlap_iff (a b c d t : Int)
    (hq : (waistSpinor a b c).Nonzero) (hu : (waistConnector d t).Nonzero)
    (ht : Not (Eq t Int.zero)) :
    let q := waistSpinor a b c
    let u := waistConnector d t
    let v := waistTurn d t q
    let s := q.normSq
    let k := u.normSq
    Iff (IntRatio.Equivalent (IntRatio.value (q.dot v) (k.mul s))
      (IntRatio.value (d.mul d) k))
      (Eq (a.mul a) ((b.mul b).add (c.mul c))) :=
  let q := waistSpinor a b c
  let u := waistConnector d t
  let v := waistTurn d t q
  let s := q.normSq
  let k := u.normSq
  let O := q.dot v
  let w := d.mul d
  have hs := Quaternion.normSq_ne_zero hq
  have hk := Quaternion.normSq_ne_zero hu
  have hden := Ternion.nat_mul_ne_zero hk hs
  have cross := IntRatio.value_cross_iff O w (k.mul s) k hden hk
  have reorder : Eq (w.mul (Int.ofNat (k.mul s)))
      ((w.mul (Int.ofNat s)).mul (Int.ofNat k)) :=
    (congrArg w.mul (Int.ofNat_mul_ofNat k s).symm).trans
      ((congrArg w.mul (Int.mul_comm (Int.ofNat k) (Int.ofNat s))).trans
        (Int.mul_assoc w (Int.ofNat s) (Int.ofNat k)).symm)
  Iff.intro
    (fun h =>
      have raw : Eq O (w.mul (Int.ofNat s)) :=
        Int.eq_of_mul_eq_mul_right (fun e => hk (Int.ofNat_inj.mp e))
          ((cross.mp h).trans reorder)
      have hz : Eq ((t.mul t).mul ((a.mul a).sub ((b.mul b).add (c.mul c)))) Int.zero :=
        (waist_turn_overlap_defect a b c d t).symm.trans
          (Int.sub_eq_zero.mpr (raw.trans (congrArg w.mul q.normSq_cast)))
      (Int.mul_eq_zero.mp hz).elim
        (fun e => False.elim ((Int.mul_ne_zero ht ht) e))
        (fun e => Int.sub_eq_zero.mp e))
    (fun h =>
      cross.mpr ((congrArg (fun x => x.mul (Int.ofNat k))
        ((waist_turn_overlap a b c d t h).trans (congrArg w.mul q.normSq_cast.symm))).trans
        reorder.symm))

end D5.S3.Quantum.AURICOmega.WaistArcClock
