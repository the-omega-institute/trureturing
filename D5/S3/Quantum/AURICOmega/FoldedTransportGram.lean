/- GID: D5/S3/Quantum/AURICOmega/FoldedTransportGram
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FoldedTransportGram
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The Gram determinant gives the exact projective loss of direct and folded integer rotors. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
import OmegaMath.Algebra.Quaternion.Shell
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.FoldedTransportGram

open Omega Omega.Quaternion.Polynomial

private def quadValues (a : Quaternion) (rest : Values) : Values :=
  .cons a.w (.cons a.x (.cons a.y (.cons a.z rest)))

private def cadd (a b : Coordinates) : Coordinates :=
  ⟨a.w.add b.w, a.x.add b.x, a.y.add b.y, a.z.add b.z⟩

private def four : Nat := Nat.zero.succ.succ.succ.succ

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem dot_relative_scalar (a b : Quaternion) :
    Eq (a.conj.mul b).w (a.dot b) :=
  let A := Coordinates.variables Nat.zero
  let B := Coordinates.variables four
  ((A.conj.mul B).w).sound (A.dot B) (quadValues a (quadValues b .nil)) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem offset_norm (n : Int) (a : Quaternion) :
    let p := (Quaternion.scalar n).add a
    Eq (p.dot p) (((Int.square n).add (Int.two.mul (n.mul a.w))).add (a.dot a)) :=
  let N := Expr.var Nat.zero
  let A := Coordinates.variables Nat.zero.succ
  let P := cadd (Coordinates.scalar N) A
  let values := Values.cons n (quadValues a .nil)
  (P.dot P).sound ((N.sq.add (Expr.one.double.mul (N.mul A.w))).add (A.dot A)) values rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem offset_dot (n : Int) (a b : Quaternion) :
    Eq (a.dot ((Quaternion.scalar n).add b)) ((n.mul a.w).add (a.dot b)) :=
  let N := Expr.var Nat.zero
  let A := Coordinates.variables Nat.zero.succ
  let B := Coordinates.variables four.succ
  (A.dot (cadd (Coordinates.scalar N) B)).sound
    ((N.mul A.w).add (A.dot B)) (.cons n (quadValues a (quadValues b .nil))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem dot_sum_three (a b c : Quaternion) :
    Eq (((a.add b).add c).dot a) (((a.dot a).add (b.dot a)).add (c.dot a)) :=
  let A := Coordinates.variables Nat.zero
  let B := Coordinates.variables four
  let C := Coordinates.variables (four.add four)
  ((cadd (cadd A B) C).dot A).sound
    (((A.dot A).add (B.dot A)).add (C.dot A))
    (quadValues a (quadValues b (quadValues c .nil))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem rotor_product_expansion (n : Int) (g h k : Quaternion)
    (hprod : Eq (g.mul h) (Quaternion.scale n k)) :
    Eq (((Quaternion.scalar n).add g).mul ((Quaternion.scalar n).add h))
      (Quaternion.scale n ((((Quaternion.scalar n).add k).add g).add h)) :=
  let a := Quaternion.scalar n
  have expand := (Quaternion.add_mul a g (a.add h)).trans
    (Eq.map₂ Quaternion.add (Quaternion.mul_add a a h) (Quaternion.mul_add g a h))
  have replace := Eq.map₂ Quaternion.add
    (Eq.map₂ Quaternion.add (Quaternion.scalar_mul n a) (Quaternion.scalar_mul n h))
    (Eq.map₂ Quaternion.add (Quaternion.mul_scalar n g) hprod)
  have reorder : Eq (((Quaternion.scale n a).add (Quaternion.scale n h)).add
      ((Quaternion.scale n g).add (Quaternion.scale n k)))
      (Quaternion.scale n (((a.add k).add g).add h)) :=
    -- This is just linear distribution and a change in the order of addition.
    let start := Nat.zero
    let N := Expr.var start
    let G := Coordinates.variables start.succ
    let H := Coordinates.variables four.succ
    let K := Coordinates.variables (four.add four).succ
    let A := Coordinates.scalar N
    let lhs := cadd (cadd (A.scale N) (H.scale N)) (cadd (G.scale N) (K.scale N))
    let rhs := (cadd (cadd (cadd A K) G) H).scale N
    let values := Values.cons n (quadValues g (quadValues h (quadValues k .nil)))
    Quaternion.ext (lhs.w.sound rhs.w values rfl) (lhs.x.sound rhs.x values rfl)
      (lhs.y.sound rhs.y values rfl) (lhs.z.sound rhs.z values rfl)
  expand.trans (replace.trans reorder)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem offset_norm_equal (n v : Int) :
    Eq (((Int.square n).add (Int.two.mul (n.mul v))).add (Int.square n))
      ((Int.two.mul n).mul (n.add v)) :=
  let N := Expr.var Nat.zero
  let V := Expr.var Nat.zero.succ
  (((N.sq.add (Expr.one.double.mul (N.mul V))).add N.sq)).sound
    ((Expr.one.double.mul N).mul (N.add V)) (.cons n (.cons v .nil)) rfl

private theorem offset_norm_same (n : Int) (a : Quaternion)
    (ha : Eq (a.dot a) (Int.square n)) :
    let p := (Quaternion.scalar n).add a
    Eq (p.dot p) ((Int.two.mul n).mul (n.add a.w)) :=
  (offset_norm n a).trans
    ((congrArg (fun t => ((Int.square n).add (Int.two.mul (n.mul a.w))).add t) ha).trans
      (offset_norm_equal n a.w))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem dot_statistics_arithmetic (n u v w : Int) :
    let p := (Int.two.mul n).mul (n.add w)
    let q := (n.mul u).add (n.mul v)
    let r := (n.mul v).add (n.mul u)
    Eq (n.mul ((p.add q).add r))
      ((Int.two.mul (Int.square n)).mul (((n.add u).add v).add w)) :=
  let N := Expr.var Nat.zero
  let U := Expr.var Nat.zero.succ
  let V := Expr.var Nat.zero.succ.succ
  let W := Expr.var Nat.zero.succ.succ.succ
  let T := Expr.one.double
  let P := (T.mul N).mul (N.add W)
  let Q := (N.mul U).add (N.mul V)
  let R := (N.mul V).add (N.mul U)
  let values := Values.cons n (.cons u (.cons v (.cons w .nil)))
  (N.mul ((P.add Q).add R)).sound
    ((T.mul N.sq).mul (((N.add U).add V).add W)) values rfl

private theorem rotor_dot (n : Int) (g h k : Quaternion)
    (hprod : Eq (g.mul h) (Quaternion.scale n k))
    (hk : Eq (k.dot k) (Int.square n))
    (hgk : Eq (g.dot k) (n.mul h.w)) (hhk : Eq (h.dot k) (n.mul g.w)) :
    let p := ((Quaternion.scalar n).add g).mul ((Quaternion.scalar n).add h)
    let q := (Quaternion.scalar n).add k
    Eq (p.dot q) ((Int.two.mul (Int.square n)).mul (((n.add g.w).add h.w).add k.w)) :=
  let q := (Quaternion.scalar n).add k
  have exp := congrArg (fun r : Quaternion => r.dot q) (rotor_product_expansion n g h k hprod)
  have linear := (Quaternion.dot_scale n ((q.add g).add h) q).trans
    (congrArg n.mul (dot_sum_three q g h))
  have gdot := (offset_dot n g k).trans (congrArg (n.mul g.w).add hgk)
  have hdot := (offset_dot n h k).trans (congrArg (n.mul h.w).add hhk)
  have stats := congrArg n.mul (Eq.map₂ Int.add
    (Eq.map₂ Int.add (offset_norm_same n k hk) gdot) hdot)
  exp.trans (linear.trans (stats.trans (dot_statistics_arithmetic n g.w h.w k.w)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem gram_factor_arithmetic (n u v w : Int) :
    let a := (Int.two.mul n).mul (n.add u)
    let b := (Int.two.mul n).mul (n.add v)
    let c := (Int.two.mul n).mul (n.add w)
    let k := (a.mul b).mul c
    let d := (Int.two.mul (Int.square n)).mul (((n.add u).add v).add w)
    let m := ((Int.two.mul (n.add u)).mul (n.add v)).mul (n.add w)
    let delta := (((Int.square n).mul n).add (((Int.two.mul u).mul v).mul w)).sub
      (n.mul (((Int.square u).add (Int.square v)).add (Int.square w)))
    let factor := (Int.two.mul Int.two).mul ((Int.square n).mul n)
    And (Eq k (factor.mul m)) (Eq (k.sub (Int.square d)) (factor.mul delta)) :=
  let N := Expr.var Nat.zero
  let U := Expr.var Nat.zero.succ
  let V := Expr.var Nat.zero.succ.succ
  let W := Expr.var Nat.zero.succ.succ.succ
  let T := Expr.one.double
  let A := (T.mul N).mul (N.add U)
  let B := (T.mul N).mul (N.add V)
  let C := (T.mul N).mul (N.add W)
  let K := (A.mul B).mul C
  let D := (T.mul N.sq).mul (((N.add U).add V).add W)
  let M := ((T.mul (N.add U)).mul (N.add V)).mul (N.add W)
  let Delta := ((N.sq.mul N).add (((T.mul U).mul V).mul W)).sub
    (N.mul ((U.sq.add V.sq).add W.sq))
  let factor := (T.mul T).mul (N.sq.mul N)
  let values := Values.cons n (.cons u (.cons v (.cons w .nil)))
  And.intro (K.sound (factor.mul M) values rfl)
    ((K.sub D.sq).sound (factor.mul Delta) values rfl)

private theorem body_product (x y z : Quaternion) (n : Int)
    (hy : Eq (Int.ofNat y.normSq) n) :
    Eq ((x.conj.mul y).mul (y.conj.mul z)) (Quaternion.scale n (x.conj.mul z)) :=
  have hyy := (Quaternion.mul_conj_eq_normSq y).trans (congrArg Quaternion.scalar hy)
  (Quaternion.mul_assoc x.conj y (y.conj.mul z)).trans
    ((congrArg x.conj.mul (Quaternion.mul_assoc y y.conj z).symm).trans
      ((congrArg (fun q : Quaternion => x.conj.mul (q.mul z)) hyy).trans
        ((congrArg x.conj.mul (Quaternion.scalar_mul n z)).trans
          (Quaternion.scale_mul_right n x.conj z))))

private theorem transport_loss_factors (x y z : Quaternion)
    (hy : Eq y.normSq x.normSq) (hz : Eq z.normSq x.normSq) :
    let n := Int.ofNat x.normSq
    let u := x.dot y
    let v := y.dot z
    let w := x.dot z
    let g := x.conj.mul y
    let h := y.conj.mul z
    let k := x.conj.mul z
    let f := (((Quaternion.scalar n).add g).mul ((Quaternion.scalar n).add h)).conj
    let d := ((Quaternion.scalar n).add k).conj
    let K := (f.dot f).mul (d.dot d)
    let m := ((Int.two.mul (n.add u)).mul (n.add v)).mul (n.add w)
    let delta := (((Int.square n).mul n).add (((Int.two.mul u).mul v).mul w)).sub
      (n.mul (((Int.square u).add (Int.square v)).add (Int.square w)))
    let factor := (Int.two.mul Int.two).mul ((Int.square n).mul n)
    And (Eq K (factor.mul m)) (Eq (K.sub (Int.square (f.dot d))) (factor.mul delta)) :=
  let n := Int.ofNat x.normSq
  let g := x.conj.mul y
  let h := y.conj.mul z
  let k := x.conj.mul z
  let u := x.dot y
  let v := y.dot z
  let w := x.dot z
  let a := (Quaternion.scalar n).add g
  let b := (Quaternion.scalar n).add h
  let p := a.mul b
  let q := (Quaternion.scalar n).add k
  let f := p.conj
  let d := q.conj
  let norm := (f.dot f).mul (d.dot d)
  let A := (Int.two.mul n).mul (n.add u)
  let B := (Int.two.mul n).mul (n.add v)
  let C := (Int.two.mul n).mul (n.add w)
  let K := (A.mul B).mul C
  let D := (Int.two.mul (Int.square n)).mul (((n.add u).add v).add w)
  let m := ((Int.two.mul (n.add u)).mul (n.add v)).mul (n.add w)
  let delta := (((Int.square n).mul n).add (((Int.two.mul u).mul v).mul w)).sub
    (n.mul (((Int.square u).add (Int.square v)).add (Int.square w)))
  have hnX : Eq (x.dot x) n := x.normSq_cast.symm
  have hnY : Eq (y.dot y) n := y.normSq_cast.symm.trans (congrArg Int.ofNat hy)
  have hnZ : Eq (z.dot z) n := z.normSq_cast.symm.trans (congrArg Int.ofNat hz)
  have hnXc := (Quaternion.dot_conj x x).trans hnX
  have hnYc := (Quaternion.dot_conj y y).trans hnY
  have hgg : Eq (g.dot g) (Int.square n) :=
    (Quaternion.dot_mul_left x.conj y y).trans (Eq.map₂ Int.mul hnXc hnY)
  have hhh : Eq (h.dot h) (Int.square n) :=
    (Quaternion.dot_mul_left y.conj z z).trans (Eq.map₂ Int.mul hnYc hnZ)
  have hkk : Eq (k.dot k) (Int.square n) :=
    (Quaternion.dot_mul_left x.conj z z).trans (Eq.map₂ Int.mul hnXc hnZ)
  have hU : Eq g.w u := dot_relative_scalar x y
  have hV : Eq h.w v := dot_relative_scalar y z
  have hW : Eq k.w w := dot_relative_scalar x z
  have hgk : Eq (g.dot k) (n.mul h.w) :=
    (Quaternion.dot_mul_left x.conj y z).trans (Eq.map₂ Int.mul hnXc hV.symm)
  have hhk : Eq (h.dot k) (n.mul g.w) :=
    (Quaternion.dot_mul_right z y.conj x.conj).trans (Eq.map₂ Int.mul hnZ
      ((Quaternion.dot_conj y x).trans ((Quaternion.dot_comm y x).trans hU.symm)))
  have hprod : Eq (g.mul h) (Quaternion.scale n k) := body_product x y z n (congrArg Int.ofNat hy)
  have hD : Eq (f.dot d) D :=
    (Quaternion.dot_conj p q).trans ((rotor_dot n g h k hprod hkk hgk hhk).trans
      (congrArg (Int.two.mul (Int.square n)).mul
        (Eq.map₂ Int.add (Eq.map₂ Int.add (congrArg n.add hU) hV) hW)))
  have hA : Eq (a.dot a) A :=
    (offset_norm_same n g hgg).trans (congrArg (fun s => (Int.two.mul n).mul (n.add s)) hU)
  have hB : Eq (b.dot b) B :=
    (offset_norm_same n h hhh).trans (congrArg (fun s => (Int.two.mul n).mul (n.add s)) hV)
  have hC : Eq (q.dot q) C :=
    (offset_norm_same n k hkk).trans (congrArg (fun s => (Int.two.mul n).mul (n.add s)) hW)
  have hK : Eq norm K := Eq.map₂ Int.mul
    ((Quaternion.dot_conj p p).trans ((Quaternion.dot_mul_left a b b).trans (Eq.map₂ Int.mul hA hB)))
    ((Quaternion.dot_conj q q).trans hC)
  let factors := gram_factor_arithmetic n u v w
  And.intro (hK.trans factors.left)
    ((Eq.map₂ Int.sub hK (congrArg Int.square hD)).trans factors.right)

/-- The cleared rotor loss satisfies M(K−L²)=ΔK, where Δ is the three-point
Gram determinant and M is the half-angle denominator factor. The normalized
loss is Δ/M on the nonantipodal positive-norm domain. -/
public theorem direct_folded_transport_gram (x y z : Quaternion)
    (hy : Eq y.normSq x.normSq) (hz : Eq z.normSq x.normSq) :
    let n := Int.ofNat x.normSq
    let u := x.dot y
    let v := y.dot z
    let w := x.dot z
    let f := (((Quaternion.scalar n).add (x.conj.mul y)).mul
      ((Quaternion.scalar n).add (y.conj.mul z))).conj
    let d := ((Quaternion.scalar n).add (x.conj.mul z)).conj
    let K := (f.dot f).mul (d.dot d)
    let m := ((Int.two.mul (n.add u)).mul (n.add v)).mul (n.add w)
    let delta := (((Int.square n).mul n).add (((Int.two.mul u).mul v).mul w)).sub
      (n.mul (((Int.square u).add (Int.square v)).add (Int.square w)))
    Eq (m.mul (K.sub (Int.square (f.dot d)))) (delta.mul K) :=
  let n := Int.ofNat x.normSq
  let u := x.dot y
  let v := y.dot z
  let w := x.dot z
  let m := ((Int.two.mul (n.add u)).mul (n.add v)).mul (n.add w)
  let delta := (((Int.square n).mul n).add (((Int.two.mul u).mul v).mul w)).sub
    (n.mul (((Int.square u).add (Int.square v)).add (Int.square w)))
  let factor := (Int.two.mul Int.two).mul ((Int.square n).mul n)
  have h := transport_loss_factors x y z hy hz
  (congrArg m.mul h.right).trans
    ((Int.mul_left_comm m factor delta).trans
      ((congrArg factor.mul (Int.mul_comm m delta)).trans
        ((Int.mul_left_comm delta factor m).symm.trans (congrArg delta.mul h.left.symm))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem right_join_factor (n u v w : Int) :
    let m := ((Int.two.mul (n.add u)).mul (n.add v)).mul (n.add w)
    let delta := (((Int.square n).mul n).add (((Int.two.mul u).mul v).mul w)).sub
      (n.mul (((Int.square u).add (Int.square v)).add (Int.square w)))
    let r := Int.two.mul ((Int.square n).add (u.mul v))
    let b := (n.sub u).mul (n.sub v)
    let q := Int.two.mul ((((n.mul (((Int.square u).add (u.mul v)).add (Int.square v))).sub
      ((Int.square n).mul n)).sub ((Int.square n).mul w)).sub ((u.mul v).mul w))
    Eq (r.mul delta) ((b.mul m).add (((n.mul w).sub (u.mul v)).mul q)) :=
  let N := Expr.var Nat.zero
  let U := Expr.var Nat.zero.succ
  let V := Expr.var Nat.zero.succ.succ
  let W := Expr.var Nat.zero.succ.succ.succ
  let T := Expr.one.double
  let M := ((T.mul (N.add U)).mul (N.add V)).mul (N.add W)
  let Delta := ((N.sq.mul N).add (((T.mul U).mul V).mul W)).sub
    (N.mul ((U.sq.add V.sq).add W.sq))
  let R := T.mul (N.sq.add (U.mul V))
  let B := (N.sub U).mul (N.sub V)
  let Q := T.mul ((((N.mul ((U.sq.add (U.mul V)).add V.sq)).sub (N.sq.mul N)).sub
    (N.sq.mul W)).sub ((U.mul V).mul W))
  (R.mul Delta).sound ((B.mul M).add (((N.mul W).sub (U.mul V)).mul Q))
    (.cons n (.cons u (.cons v (.cons w .nil)))) rfl

/-- At an exactly orthogonal join, the cleared loss is
2(N²+UV)(K−L²)=(N−U)(N−V)K. -/
public theorem right_join_transport_gram (x y z : Quaternion)
    (hy : Eq y.normSq x.normSq) (hz : Eq z.normSq x.normSq)
    (horth : Eq ((Int.ofNat x.normSq).mul (x.dot z)) ((x.dot y).mul (y.dot z))) :
    let n := Int.ofNat x.normSq
    let u := x.dot y
    let v := y.dot z
    let f := (((Quaternion.scalar n).add (x.conj.mul y)).mul
      ((Quaternion.scalar n).add (y.conj.mul z))).conj
    let d := ((Quaternion.scalar n).add (x.conj.mul z)).conj
    let K := (f.dot f).mul (d.dot d)
    Eq ((Int.two.mul ((Int.square n).add (u.mul v))).mul (K.sub (Int.square (f.dot d))))
      (((n.sub u).mul (n.sub v)).mul K) :=
  let n := Int.ofNat x.normSq
  let u := x.dot y
  let v := y.dot z
  let w := x.dot z
  let m := ((Int.two.mul (n.add u)).mul (n.add v)).mul (n.add w)
  let delta := (((Int.square n).mul n).add (((Int.two.mul u).mul v).mul w)).sub
    (n.mul (((Int.square u).add (Int.square v)).add (Int.square w)))
  let r := Int.two.mul ((Int.square n).add (u.mul v))
  let b := (n.sub u).mul (n.sub v)
  let q := Int.two.mul ((((n.mul (((Int.square u).add (u.mul v)).add (Int.square v))).sub
    ((Int.square n).mul n)).sub ((Int.square n).mul w)).sub ((u.mul v).mul w))
  let factor := (Int.two.mul Int.two).mul ((Int.square n).mul n)
  have defect : Eq ((n.mul w).sub (u.mul v)) Int.zero :=
    (congrArg (fun a => a.sub (u.mul v)) horth).trans (Int.sub_self (u.mul v))
  have arithmetic : Eq (r.mul delta) (b.mul m) :=
    (right_join_factor n u v w).trans
      ((congrArg (b.mul m).add ((congrArg (fun a => a.mul q) defect).trans (Int.zero_mul q))).trans
        (Int.add_zero (b.mul m)))
  have h := transport_loss_factors x y z hy hz
  (congrArg r.mul h.right).trans
    ((Int.mul_left_comm r factor delta).trans
      ((congrArg factor.mul arithmetic).trans
        ((Int.mul_left_comm b factor m).symm.trans (congrArg b.mul h.left.symm))))

end D5.S3.Quantum.AURICOmega.FoldedTransportGram
