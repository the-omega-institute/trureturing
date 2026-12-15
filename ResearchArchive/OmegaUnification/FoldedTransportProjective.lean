/- GID: D5/S3/Quantum/AURICOmega/FoldedTransportProjective
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FoldedTransportProjective
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite exact projective transport quotients on the nonantipodal integer carrier. -/

module
prelude
public import D5.S3.Quantum.AURICOmega.FoldedTransportGram
public import OmegaMath.Ternion.Heap.Fidelity
import all OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Order
import all OmegaInit.Prelude

namespace D5.S3.Quantum.AURICOmega.FoldedTransportProjective

open Omega Omega.Quaternion.Polynomial
open D5.S3.Quantum.AURICOmega.FoldedTransportGram

private theorem neg_value (x : Int) (d : Nat) :
    Eq (IntRatio.value x d).neg (IntRatio.value x.neg d) :=
  Nat.rec (motive := fun n => Eq (IntRatio.value x n).neg (IntRatio.value x.neg n))
    rfl (fun _ _ => rfl) d

private theorem cleared_deficit (f d : Quaternion) (m delta : Int)
    (hf : f.Nonzero) (hd : d.Nonzero) (hm : Int.zero.lt m)
    (cross : let k := (f.dot f).mul (d.dot d)
      Eq (m.mul (k.sub (Int.square (f.dot d)))) (delta.mul k)) :
    IntRatio.Equivalent ((IntRatio.ofInt Int.one).sub (Ternion.kappa f d))
      (IntRatio.value delta m.natAbs) :=
  let den := f.normSq.mul d.normSq
  let k := Int.ofNat den
  let num := Int.square (f.dot d)
  have hden := Ternion.nat_mul_ne_zero (Quaternion.normSq_ne_zero hf)
    (Quaternion.normSq_ne_zero hd)
  have hcast : Eq k ((f.dot f).mul (d.dot d)) :=
    Eq.map₂ Int.mul f.normSq_cast d.normSq_cast
  have hmCast : Eq (Int.ofNat m.natAbs) m := (Int.eq_natAbs_of_nonneg (Int.le_of_lt hm)).symm
  have hm0 : Not (Eq m.natAbs Nat.zero) := fun h => Int.ne_of_gt hm (Int.natAbs_eq_zero.mp h)
  have hnum : IntRatio.Equivalent ((IntRatio.ofInt Int.one).sub (Ternion.kappa f d))
      (IntRatio.value (k.sub num) den) :=
    (IntRatio.sub_congr (IntRatio.value_self den hden).symm
      (IntRatio.equivalent_refl (IntRatio.value num den))).trans
      (Eq.subst (motive := fun v => IntRatio.Equivalent ((IntRatio.value k den).add v)
        (IntRatio.value (k.sub num) den)) (neg_value num den).symm
        (IntRatio.value_add_same k num.neg den))
  have hcross : Eq ((k.sub num).mul (Int.ofNat m.natAbs)) (delta.mul k) :=
    (congrArg (k.sub num).mul hmCast).trans
      ((Int.mul_comm (k.sub num) m).trans
        ((congrArg (fun a : Int => m.mul (a.sub num)) hcast).trans
          (cross.trans (congrArg delta.mul hcast.symm))))
  hnum.trans ((IntRatio.value_cross_iff (k.sub num) delta den m.natAbs hden hm0).mpr hcross)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem relative_scalar (a b : Quaternion) : Eq (a.conj.mul b).w (a.dot b) :=
  let i := Nat.zero
  let A := Coordinates.variables i
  let B := Coordinates.variables i.succ.succ.succ.succ
  let values := Values.cons a.w (.cons a.x (.cons a.y (.cons a.z
    (.cons b.w (.cons b.x (.cons b.y (.cons b.z .nil)))))))
  (A.conj.mul B).w.sound (A.dot B) values rfl

private theorem offset_nonzero (n : Int) (a b : Quaternion)
    (h : Int.zero.lt (n.add (a.dot b))) :
    ((Quaternion.scalar n).add (a.conj.mul b)).Nonzero :=
  fun e => Int.ne_of_gt h ((congrArg n.add (relative_scalar a b)).symm.trans e.left)

private theorem conjugate_nonzero (a : Quaternion) (h : a.Nonzero) : a.conj.Nonzero :=
  Quaternion.nonzero_of_normSq_ne_zero (fun e =>
    Quaternion.normSq_ne_zero h ((Quaternion.normSq_conj a).symm.trans e))

/-- For positive half-angle factors, the exact cleared Gram loss is a finite
projective fidelity deficit. Both original rotor norms are nonzero. -/
public theorem direct_folded_projective_deficit (x y z : Quaternion)
    (hy : Eq y.normSq x.normSq) (hz : Eq z.normSq x.normSq)
    (hu : Int.zero.lt ((Int.ofNat x.normSq).add (x.dot y)))
    (hv : Int.zero.lt ((Int.ofNat x.normSq).add (y.dot z)))
    (hw : Int.zero.lt ((Int.ofNat x.normSq).add (x.dot z))) :
    let n := Int.ofNat x.normSq
    let u := x.dot y
    let v := y.dot z
    let w := x.dot z
    let f := (((Quaternion.scalar n).add (x.conj.mul y)).mul
      ((Quaternion.scalar n).add (y.conj.mul z))).conj
    let d := ((Quaternion.scalar n).add (x.conj.mul z)).conj
    let m := ((Int.two.mul (n.add u)).mul (n.add v)).mul (n.add w)
    let delta := (((Int.square n).mul n).add (((Int.two.mul u).mul v).mul w)).sub
      (n.mul (((Int.square u).add (Int.square v)).add (Int.square w)))
    IntRatio.Equivalent ((IntRatio.ofInt Int.one).sub (Ternion.kappa f d))
      (IntRatio.value delta m.natAbs) :=
  let n := Int.ofNat x.normSq
  let u := x.dot y
  let v := y.dot z
  let w := x.dot z
  let a := (Quaternion.scalar n).add (x.conj.mul y)
  let b := (Quaternion.scalar n).add (y.conj.mul z)
  let c := (Quaternion.scalar n).add (x.conj.mul z)
  let f := (a.mul b).conj
  let d := c.conj
  let m := ((Int.two.mul (n.add u)).mul (n.add v)).mul (n.add w)
  let delta := (((Int.square n).mul n).add (((Int.two.mul u).mul v).mul w)).sub
    (n.mul (((Int.square u).add (Int.square v)).add (Int.square w)))
  have hf := conjugate_nonzero (a.mul b) (Quaternion.nonzero_mul
    (offset_nonzero n x y hu) (offset_nonzero n y z hv))
  have hd := conjugate_nonzero c (offset_nonzero n x z hw)
  have hm : Int.zero.lt m := Int.mul_pos (Int.mul_pos (Int.mul_pos
    (Int.ofNat_succ_pos Nat.one) hu) hv) hw
  cleared_deficit f d m delta hf hd hm (direct_folded_transport_gram x y z hy hz)

/-- At a right join the positive integer denominator reduces to twice the
sum of the squared common norm and the product of the two overlaps. -/
public theorem right_join_projective_deficit (x y z : Quaternion)
    (hy : Eq y.normSq x.normSq) (hz : Eq z.normSq x.normSq)
    (hn : Int.zero.lt (Int.ofNat x.normSq))
    (hu : Int.zero.lt ((Int.ofNat x.normSq).add (x.dot y)))
    (hv : Int.zero.lt ((Int.ofNat x.normSq).add (y.dot z)))
    (hw : Int.zero.lt ((Int.ofNat x.normSq).add (x.dot z)))
    (horth : Eq ((Int.ofNat x.normSq).mul (x.dot z)) ((x.dot y).mul (y.dot z))) :
    let n := Int.ofNat x.normSq
    let u := x.dot y
    let v := y.dot z
    let f := (((Quaternion.scalar n).add (x.conj.mul y)).mul
      ((Quaternion.scalar n).add (y.conj.mul z))).conj
    let d := ((Quaternion.scalar n).add (x.conj.mul z)).conj
    let m := Int.two.mul ((Int.square n).add (u.mul v))
    IntRatio.Equivalent ((IntRatio.ofInt Int.one).sub (Ternion.kappa f d))
      (IntRatio.value ((n.sub u).mul (n.sub v)) m.natAbs) :=
  let n := Int.ofNat x.normSq
  let u := x.dot y
  let v := y.dot z
  let w := x.dot z
  let a := (Quaternion.scalar n).add (x.conj.mul y)
  let b := (Quaternion.scalar n).add (y.conj.mul z)
  let c := (Quaternion.scalar n).add (x.conj.mul z)
  let f := (a.mul b).conj
  let d := c.conj
  let m := Int.two.mul ((Int.square n).add (u.mul v))
  have hf := conjugate_nonzero (a.mul b) (Quaternion.nonzero_mul
    (offset_nonzero n x y hu) (offset_nonzero n y z hv))
  have hd := conjugate_nonzero c (offset_nonzero n x z hw)
  have hmul : Eq (n.mul (n.add w)) ((Int.square n).add (u.mul v)) :=
    (Int.mul_add n n w).trans (congrArg (Int.square n).add horth)
  have hm : Int.zero.lt m := Int.mul_pos (Int.ofNat_succ_pos Nat.one)
    (Eq.subst (motive := Int.zero.lt) hmul (Int.mul_pos hn hw))
  cleared_deficit f d m ((n.sub u).mul (n.sub v)) hf hd hm
    (right_join_transport_gram x y z hy hz horth)

private theorem positive_value (n : Int) (den : Nat) (hn : Int.zero.lt n)
    (hd : Not (Eq den Nat.zero)) : IntRatio.Lt (IntRatio.ofInt Int.zero) (IntRatio.value n den) :=
  (Nat.rec (motive := fun d => Not (Eq d Nat.zero) →
    IntRatio.Lt (IntRatio.ofInt Int.zero) (IntRatio.value n d))
    (fun h => False.elim (h rfl))
    (fun k _ _ =>
      let d := IntRatio.denominator k
      have left := Int.zero_mul d
      have right := Int.mul_one n
      have hle : (Int.zero.mul d).le (n.mul Int.one) :=
        Eq.subst (motive := fun t => t.le (n.mul Int.one)) left.symm
          (Eq.subst (motive := Int.zero.le) right.symm (Int.le_of_lt hn))
      have hne : Not (IntRatio.Equivalent (IntRatio.ofInt Int.zero) (IntRatio.fraction n k)) :=
        fun e => Int.ne_of_gt hn ((right.symm.trans e.symm).trans left)
      And.intro hle hne) den) hd

/-- The loss at a nondegenerate acute right join is strictly positive as an
exact Omega ratio. This separates the two projective rotation spinors. -/
public theorem right_join_projective_deficit_pos (x y z : Quaternion)
    (hy : Eq y.normSq x.normSq) (hz : Eq z.normSq x.normSq)
    (hn : Int.zero.lt (Int.ofNat x.normSq))
    (hu : Int.zero.lt ((Int.ofNat x.normSq).add (x.dot y)))
    (hv : Int.zero.lt ((Int.ofNat x.normSq).add (y.dot z)))
    (hw : Int.zero.lt ((Int.ofNat x.normSq).add (x.dot z)))
    (horth : Eq ((Int.ofNat x.normSq).mul (x.dot z)) ((x.dot y).mul (y.dot z)))
    (hU : Int.lt (x.dot y) (Int.ofNat x.normSq))
    (hV : Int.lt (y.dot z) (Int.ofNat x.normSq)) :
    let n := Int.ofNat x.normSq
    let f := (((Quaternion.scalar n).add (x.conj.mul y)).mul
      ((Quaternion.scalar n).add (y.conj.mul z))).conj
    let d := ((Quaternion.scalar n).add (x.conj.mul z)).conj
    IntRatio.Lt (IntRatio.ofInt Int.zero)
      ((IntRatio.ofInt Int.one).sub (Ternion.kappa f d)) :=
  let n := Int.ofNat x.normSq
  let u := x.dot y
  let v := y.dot z
  let w := x.dot z
  let m := Int.two.mul ((Int.square n).add (u.mul v))
  let numerator := (n.sub u).mul (n.sub v)
  have hmul : Eq (n.mul (n.add w)) ((Int.square n).add (u.mul v)) :=
    (Int.mul_add n n w).trans (congrArg (Int.square n).add horth)
  have hm : Int.zero.lt m := Int.mul_pos (Int.ofNat_succ_pos Nat.one)
    (Eq.subst (motive := Int.zero.lt) hmul (Int.mul_pos hn hw))
  have hm0 : Not (Eq m.natAbs Nat.zero) := fun e => Int.ne_of_gt hm (Int.natAbs_eq_zero.mp e)
  have hnum : Int.zero.lt numerator := Int.mul_pos (Int.sub_pos_of_lt hU) (Int.sub_pos_of_lt hV)
  (IntRatio.lt_congr (IntRatio.equivalent_refl (IntRatio.ofInt Int.zero))
    (right_join_projective_deficit x y z hy hz hn hu hv hw horth)).mpr
    (positive_value numerator m.natAbs hnum hm0)

private def shellGramScale (n u v w : Int) : Prop :=
  let s := n.add (n.sub Int.one)
  let m := ((Int.two.mul (n.add u)).mul (n.add v)).mul (n.add w)
  let delta := (((Int.square n).mul n).add (((Int.two.mul u).mul v).mul w)).sub
    (n.mul (((Int.square u).add (Int.square v)).add (Int.square w)))
  Eq (delta.mul (Int.square s)) m

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem attaining_shell_gram_scale (n : Int) :
    shellGramScale n (n.sub Int.one) (n.sub Int.one) (n.sub Int.two) :=
  let N := Expr.var Nat.zero
  let U := N.sub Expr.one
  let W := N.sub Expr.one.double
  let S := N.add U
  let M := ((Expr.one.double.mul (N.add U)).mul (N.add U)).mul (N.add W)
  let D := ((N.sq.mul N).add (((Expr.one.double.mul U).mul U).mul W)).sub
    (N.mul ((U.sq.add U.sq).add W.sq))
  (D.mul S.sq).sound M (.cons n .nil) rfl

/-- At the arithmetic equality shell, the exact projective loss of whole-arc
transport is 1/(2N−1)². This applies in particular to the native Pell witnesses. -/
public theorem attaining_shell_projective_deficit (x y z : Quaternion)
    (hy : Eq y.normSq x.normSq) (hz : Eq z.normSq x.normSq)
    (hu : Int.zero.lt ((Int.ofNat x.normSq).add (x.dot y)))
    (hv : Int.zero.lt ((Int.ofNat x.normSq).add (y.dot z)))
    (hw : Int.zero.lt ((Int.ofNat x.normSq).add (x.dot z)))
    (eu : Eq (x.dot y) ((Int.ofNat x.normSq).sub Int.one))
    (ev : Eq (y.dot z) ((Int.ofNat x.normSq).sub Int.one))
    (ew : Eq (x.dot z) ((Int.ofNat x.normSq).sub Int.two)) :
    let n := Int.ofNat x.normSq
    let f := (((Quaternion.scalar n).add (x.conj.mul y)).mul
      ((Quaternion.scalar n).add (y.conj.mul z))).conj
    let d := ((Quaternion.scalar n).add (x.conj.mul z)).conj
    let s := n.add (n.sub Int.one)
    IntRatio.Equivalent ((IntRatio.ofInt Int.one).sub (Ternion.kappa f d))
      (IntRatio.value Int.one (Int.square s).natAbs) :=
  let n := Int.ofNat x.normSq
  let u := x.dot y
  let v := y.dot z
  let w := x.dot z
  let s := n.add (n.sub Int.one)
  let k := Int.square s
  let m := ((Int.two.mul (n.add u)).mul (n.add v)).mul (n.add w)
  let delta := (((Int.square n).mul n).add (((Int.two.mul u).mul v).mul w)).sub
    (n.mul (((Int.square u).add (Int.square v)).add (Int.square w)))
  have hs : Int.zero.lt s := Eq.subst (motive := Int.zero.lt) (congrArg n.add eu) hu
  have hk : Int.zero.lt k := Int.mul_pos hs hs
  have hm : Int.zero.lt m := Int.mul_pos (Int.mul_pos (Int.mul_pos
    (Int.ofNat_succ_pos Nat.one) hu) hv) hw
  have hk0 : Not (Eq k.natAbs Nat.zero) := fun e => Int.ne_of_gt hk (Int.natAbs_eq_zero.mp e)
  have hm0 : Not (Eq m.natAbs Nat.zero) := fun e => Int.ne_of_gt hm (Int.natAbs_eq_zero.mp e)
  have hc : shellGramScale n u v w :=
    Eq.subst (motive := fun a => shellGramScale n u v a) ew.symm
      (Eq.subst (motive := fun a => shellGramScale n u a (n.sub Int.two)) ev.symm
        (Eq.subst (motive := fun a => shellGramScale n a (n.sub Int.one) (n.sub Int.two)) eu.symm
          (attaining_shell_gram_scale n)))
  have hkCast : Eq (Int.ofNat k.natAbs) k := (Int.eq_natAbs_of_nonneg (Int.le_of_lt hk)).symm
  have hmCast : Eq (Int.ofNat m.natAbs) m := (Int.eq_natAbs_of_nonneg (Int.le_of_lt hm)).symm
  have cross : Eq (delta.mul (Int.ofNat k.natAbs)) (Int.one.mul (Int.ofNat m.natAbs)) :=
    (congrArg delta.mul hkCast).trans
      (hc.trans ((Int.one_mul m).symm.trans (congrArg Int.one.mul hmCast.symm)))
  (direct_folded_projective_deficit x y z hy hz hu hv hw).trans
    ((IntRatio.value_cross_iff delta Int.one m.natAbs k.natAbs hm0 hk0).mpr cross)

end D5.S3.Quantum.AURICOmega.FoldedTransportProjective
