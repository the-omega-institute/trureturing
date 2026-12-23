/- GID: D5/S3/Quantum/FourierCircuit/EqualSpokeFourierCollision
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/EqualSpokeFourierCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A normalized equal-spoke cyclic autocorrelation forces a Fourier entry collision or real mode. -/

import Mathlib.Tactic.Linarith
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open List

namespace MUB.EqualSpokeFourier

abbrev Key := Int × Int × Bool
abbrev Expr := List (Key × Int)

private def collect (k : Key) (b : Int) : Expr → Expr
  | [] => if b=0 then [] else [(k,b)]
  | (k',a)::xs =>
    if k=k' then
      if a+b=0 then xs else (k',a+b)::xs
    else (k',a)::collect k b xs

private def atom (i j : Int) (b : Bool) (n : Int) : Expr := [((i,j,b),n)]
private def con (n : Int) : Expr := atom 0 0 false n
private def add (a b : Expr) : Expr := b.foldl (fun t (k,c) => collect k c t) a
private def neg (a : Expr) : Expr := a.map fun (k,c) => (k,-c)
private def sub (a b : Expr) : Expr := add a (neg b)

private def mul (a b : Expr) : Expr :=
  a.foldl (fun t ((i,j,k),x) =>
    b.foldl (fun r ((i',j',k'),y) =>
      if k && k' then
        collect (i+i',j+j',true) (-x*y) (collect (i+i',j+j',false) (-x*y) r)
      else collect (i+i',j+j',k || k') (x*y) r) t) []

private def formStar (a : Expr) : Expr :=
  a.foldl (fun t ((i,j,k),x) =>
    if k then collect (-i,-j,true) (-x) (collect (-i,-j,false) (-x) t)
    else collect (-i,-j,false) x t) []

private def sq (a : Expr) := mul a a
private def cube (a : Expr) := mul a (sq a)
private def norm (a : Expr) := mul a (formStar a)
private def u : Expr := atom 1 0 false 1
private def v : Expr := atom 0 1 false 1
private def w : Expr := atom 0 0 true 1
private def z0 := add (con 1) (add u v)
private def z1 := add (con 1) (add (mul u w) (mul v (sq w)))
private def z2 := add (con 1) (add (mul u (sq w)) (mul v w))
private def a0 := sub (con 6) (norm z0)
private def a1 := sub (con 6) (norm z1)
private def a2 := sub (con 6) (norm z2)
private def b0 := sq z0
private def b1 := sq z1
private def b2 := sq z2
private def sum3 (a b c : Expr) := add a (add b c)
private def c := add (sum3 (mul a0 a1) (mul a1 a2) (mul a2 a0))
  (sum3 (mul b0 (formStar b1)) (mul b1 (formStar b2)) (mul b2 (formStar b0)))
private def l := sum3 (mul b0 a1) (mul b1 a2) (mul b2 a0)
private def m := sum3 (mul a0 (formStar b1)) (mul a1 (formStar b2)) (mul a2 (formStar b0))
private def delta := sub (norm l) (norm m)
private def n := sub (mul m (formStar c)) (mul (formStar l) c)
private def residual := sub (norm n) (sq delta)
private def factored :=
  let p := mul u v
  let f := sq (sub (cube u) (cube v))
  let g := sq (sub p (con 1))
  let h := sq (sum3 (sq p) (mul (con 4) p) (con 1))
  mul (atom (-6) (-6) false 8748) (mul f (mul g h))

set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def z0Vec : Expr := [((0, 0, false), 1), ((1, 0, false), 1), ((0, 1, false), 1)]
private theorem z0Cert : z0 = z0Vec := by
  decide

private def z1Vec : Expr := [((0, 0, false), 1), ((1, 0, true), 1), ((0, 1, false), (-1)), ((0, 1, true), (-1))]
private theorem z1Cert : z1 = z1Vec := by
  decide

private def z2Vec : Expr := [((0, 0, false), 1), ((1, 0, false), (-1)), ((1, 0, true), (-1)), ((0, 1, true), 1)]
private theorem z2Cert : z2 = z2Vec := by
  decide

private def a0Vec : Expr := [((0, 0, false), 3), (((-1), 0, false), (-1)), ((0, (-1), false), (-1)), ((1, 0, false), (-1)), ((1, (-1), false), (-1)), ((0, 1, false), (-1)), (((-1), 1, false), (-1))]
private theorem a0Cert : a0 = a0Vec := by
  unfold a0
  rw [z0Cert]
  decide

private def a1Vec : Expr := [((0, 0, false), 3), (((-1), 0, false), 1), (((-1), 0, true), 1), ((0, (-1), true), (-1)), ((1, 0, true), (-1)), ((1, (-1), false), 1), ((1, (-1), true), 1), ((0, 1, false), 1), (((-1), 1, true), (-1)), ((0, 1, true), 1)]
private theorem a1Cert : a1 = a1Vec := by
  unfold a1
  rw [z1Cert]
  decide

private def a2Vec : Expr := [((0, 0, false), 3), (((-1), 0, true), (-1)), ((0, (-1), false), 1), ((0, (-1), true), 1), ((1, 0, false), 1), ((1, (-1), true), (-1)), ((1, 0, true), 1), ((0, 1, true), (-1)), (((-1), 1, false), 1), (((-1), 1, true), 1)]
private theorem a2Cert : a2 = a2Vec := by
  unfold a2
  rw [z2Cert]
  decide

private def b0Vec : Expr := [((0, 0, false), 1), ((1, 0, false), 2), ((0, 1, false), 2), ((2, 0, false), 1), ((1, 1, false), 2), ((0, 2, false), 1)]
private theorem b0Cert : b0 = b0Vec := by
  unfold b0
  rw [z0Cert]
  decide

private def b1Vec : Expr := [((0, 0, false), 1), ((1, 0, true), 2), ((0, 1, false), (-2)), ((0, 1, true), (-2)), ((2, 0, false), (-1)), ((2, 0, true), (-1)), ((1, 1, false), 2), ((0, 2, true), 1)]
private theorem b1Cert : b1 = b1Vec := by
  unfold b1
  rw [z1Cert]
  decide

private def b2Vec : Expr := [((0, 0, false), 1), ((1, 0, false), (-2)), ((1, 0, true), (-2)), ((0, 1, true), 2), ((2, 0, true), 1), ((1, 1, false), 2), ((0, 2, false), (-1)), ((0, 2, true), (-1))]
private theorem b2Cert : b2 = b2Vec := by
  unfold b2
  rw [z2Cert]
  decide

private def cVec : Expr := [((0, 0, false), 18), (((-1), (-1), false), 3), ((1, (-2), false), (-9)), ((2, (-1), false), (-3)), ((1, 1, false), 3), (((-2), 1, false), (-3)), (((-1), 2, false), (-9)), ((1, (-2), true), (-6)), (((-2), 1, true), 6), ((2, (-1), true), 6), (((-1), 2, true), (-6))]
private theorem cCert : c = cVec := by
  unfold c
  simp only [a0Cert,a1Cert,a2Cert,b0Cert,b1Cert,b2Cert]
  decide

private def lVec : Expr := [((0, 0, false), 15), ((2, (-1), false), 6), ((2, (-1), true), 3), ((1, 1, false), 27), (((-1), 2, true), (-3)), ((3, 0, true), (-3)), (((-1), 2, false), 3), ((0, 3, false), 3), ((0, 3, true), 3)]
private theorem lCert : l = lVec := by
  unfold l
  simp only [a0Cert,a1Cert,a2Cert,b0Cert,b1Cert,b2Cert]
  decide

private def mVec : Expr := [((0, 0, false), 15), (((-1), (-1), false), 27), (((-3), 0, true), (-3)), ((0, (-3), false), 3), ((0, (-3), true), 3), ((1, (-2), false), 3), ((1, (-2), true), (-3)), (((-2), 1, true), 3), (((-2), 1, false), 6)]
private theorem mCert : m = mVec := by
  unfold m
  simp only [a0Cert,a1Cert,a2Cert,b0Cert,b1Cert,b2Cert]
  decide

private def deltaVec : Expr := [(((-2), 1, false), (-45)), (((-2), 1, true), (-90)), ((1, (-2), false), 45), ((1, (-2), true), 90), (((-3), 0, false), 45), (((-3), 0, true), 90), ((0, (-3), true), (-90)), ((2, (-1), false), 45), ((3, (-3), false), 18), ((3, (-3), true), 36), ((2, (-4), true), (-18)), ((2, (-1), true), 90), ((2, (-4), false), (-9)), (((-1), 2, false), (-45)), (((-1), 2, true), (-90)), (((-3), 3, true), (-36)), (((-4), 2, false), 9), ((3, 0, true), (-90)), ((4, (-2), true), (-18)), ((4, (-2), false), (-9)), (((-4), 2, true), 18), ((0, 3, false), 45), (((-2), 4, false), 9), ((0, 3, true), 90), (((-2), 4, true), 18), ((3, 0, false), (-45)), (((-3), 3, false), (-18)), ((0, (-3), false), (-45))]
private theorem deltaCert : delta = deltaVec := by
  unfold delta
  rw [lCert,mCert]
  decide

private def nVec : Expr := [(((-1), 2, false), 99), (((-2), 1, false), 117), ((2, (-1), false), (-99)), ((1, (-2), false), (-117)), (((-1), 2, true), 198), ((2, (-1), true), (-198)), (((-2), 1, true), 234), ((1, (-2), true), (-234)), (((-3), 0, false), (-207)), ((0, (-3), false), 207), (((-3), 0, true), (-414)), ((0, (-3), true), 414), (((-5), 1, true), 18), (((-4), (-1), true), (-18)), (((-4), 2, false), (-18)), (((-5), 1, false), 9), (((-1), (-4), false), 9), ((1, (-5), false), (-9)), ((1, (-5), true), (-18)), (((-1), (-4), true), 18), ((3, (-3), false), (-9)), ((3, (-3), true), (-18)), ((2, (-4), true), 36), (((-3), 3, true), 18), (((-3), 3, false), 9), (((-4), 2, true), (-36)), ((2, (-4), false), 18), (((-4), (-1), false), (-9))]
private theorem nCert : n = nVec := by
  unfold n
  simp only [cCert,lCert,mCert]
  decide

private def nNormVec : Expr := [((0, 0, false), 401436), ((1, 1, false), (-66582)), (((-3), 3, false), (-199260)), (((-2), 4, false), 32319), ((2, 2, false), (-128790)), (((-1), 5, false), 64638), ((4, 1, false), 2430), ((3, 3, false), (-5346)), ((3, 0, false), (-7290)), ((0, 6, false), 2673), (((-2), 7, false), (-2430)), (((-4), 5, false), (-4860)), (((-3), 6, false), 7290), ((2, (-1), false), 4860), (((-1), (-1), false), (-66582)), (((-4), 2, false), 32319), (((-5), 4, false), (-4860)), ((1, (-2), false), 4860), ((3, (-3), false), (-199260)), ((4, (-2), false), 32319), ((5, (-1), false), 64638), ((7, (-2), false), (-2430)), ((6, 0, false), 2673), ((6, (-3), false), 7290), ((1, 4, false), 2430), (((-1), 2, false), 4860), ((0, 3, false), (-7290)), ((5, (-4), false), (-4860)), ((2, (-4), false), 32319), (((-2), 1, false), 4860), ((4, (-5), false), (-4860)), (((-2), (-2), false), (-128790)), (((-5), 1, false), 64638), ((0, (-3), false), (-7290)), ((1, (-5), false), 64638), (((-3), 0, false), (-7290)), ((3, (-6), false), 7290), (((-4), (-1), false), 2430), (((-7), 2, false), (-2430)), (((-8), 4, false), (-243)), (((-7), 5, false), 972), (((-3), (-3), false), (-5346)), (((-6), 0, false), 2673), (((-1), (-4), false), 2430), (((-5), 7, false), 972), (((-6), 6, false), (-1458)), ((0, (-6), false), 2673), ((2, (-7), false), (-2430)), ((6, (-6), false), (-1458)), ((5, (-7), false), 972), ((4, (-8), false), (-243)), ((8, (-4), false), (-243)), ((7, (-5), false), 972), (((-4), 8, false), (-243)), (((-6), 3, false), 7290)]
private theorem nNormCert : norm n = nNormVec := by
  rw [nCert]
  decide

private def dSqVec : Expr := [(((-5), 1, false), 12150), ((0, 0, false), 51516), ((1, (-2), false), 4860), ((0, (-3), false), (-7290)), (((-3), 3, false), (-24300)), (((-6), 3, false), 7290), ((2, (-1), false), 4860), (((-4), 5, false), (-4860)), ((1, 1, false), (-14094)), (((-5), 4, false), (-4860)), (((-2), (-2), false), (-23814)), ((3, (-3), false), (-24300)), ((4, (-5), false), (-4860)), ((3, (-6), false), 7290), (((-3), 0, false), (-7290)), ((5, (-4), false), (-4860)), (((-1), 2, false), 4860), (((-2), 1, false), 4860), ((1, (-5), false), 12150), (((-6), 0, false), (-6075)), (((-1), (-4), false), 2430), (((-7), 2, false), (-2430)), (((-3), (-3), false), 12150), ((0, (-6), false), (-6075)), ((2, (-7), false), (-2430)), (((-4), (-1), false), 2430), ((6, (-3), false), 7290), ((2, 2, false), (-23814)), ((0, 3, false), (-7290)), ((5, (-1), false), 12150), ((6, (-6), false), (-1458)), ((5, (-7), false), 972), (((-1), (-1), false), (-14094)), ((7, (-5), false), 972), ((3, 0, false), (-7290)), ((4, (-8), false), (-243)), ((2, (-4), false), 6075), (((-4), 2, false), 6075), (((-1), 5, false), 12150), (((-3), 6, false), 7290), (((-6), 6, false), (-1458)), (((-7), 5, false), 972), (((-5), 7, false), 972), (((-8), 4, false), (-243)), ((4, (-2), false), 6075), ((6, 0, false), (-6075)), ((7, (-2), false), (-2430)), ((3, 3, false), 12150), ((1, 4, false), 2430), ((8, (-4), false), (-243)), ((4, 1, false), 2430), (((-2), 4, false), 6075), ((0, 6, false), (-6075)), (((-2), 7, false), (-2430)), (((-4), 8, false), (-243))]
private theorem dSqCert : sq delta = dSqVec := by
  rw [deltaCert]
  decide

private def factoredVec : Expr := [((6, 0, false), 8748), ((5, (-1), false), 52488), ((4, (-2), false), 26244), ((3, (-3), false), (-174960)), ((2, (-4), false), 26244), ((1, (-5), false), 52488), ((0, (-6), false), 8748), ((3, 3, false), (-17496)), ((2, 2, false), (-104976)), ((1, 1, false), (-52488)), ((0, 0, false), 349920), (((-1), (-1), false), (-52488)), (((-2), (-2), false), (-104976)), (((-3), (-3), false), (-17496)), ((0, 6, false), 8748), (((-1), 5, false), 52488), (((-2), 4, false), 26244), (((-3), 3, false), (-174960)), (((-4), 2, false), 26244), (((-5), 1, false), 52488), (((-6), 0, false), 8748)]
private theorem factoredCert : factored = factoredVec := by
  decide

private theorem certifiedResidual : sub residual factored = [] := by
  unfold residual
  rw [nNormCert,dSqCert,factoredCert]
  decide

#print axioms certifiedResidual

section Semantic

variable {F : Type*} [Field F] [StarRing F]
variable (U V W : F)

private def mon (k : Key) : F :=
  U ^ k.1 * V ^ k.2.1 * (if k.2.2 then W else 1)

private def ev : Expr → F
  | [] => 0
  | (k,a)::xs => (a:F) * mon U V W k + ev xs

private theorem evCollect (k : Key) (a : Int) (xs : Expr) :
    ev U V W (collect k a xs) = (a:F)*mon U V W k+ev U V W xs := by
  induction xs with
  | nil =>
    by_cases h : a=0 <;> simp [collect,ev,h]
  | cons p xs ih =>
    obtain ⟨k',b⟩ := p
    by_cases h : k=k'
    · subst k'
      by_cases h' : b+a=0
      · simp [collect,ev,h']
        have H := congrArg (fun n : Int => (n:F)) h'
        push_cast at H
        rw [show (a:F) = -(b:F) by exact eq_neg_of_add_eq_zero_right H]
        ring
      · simp [collect,ev,h']
        ring
    · simp [collect,ev,h,ih]
      ring

private theorem evAdd (a b : Expr) :
    ev U V W (add a b) = ev U V W a + ev U V W b := by
  unfold add
  induction b generalizing a with
  | nil => simp [ev]
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    simp only [List.foldl_cons,ih,evCollect,ev]
    ring

private theorem evNeg (a : Expr) : ev U V W (neg a) = -ev U V W a := by
  induction a with
  | nil => simp [neg,ev]
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    simp [neg,ev,show ev U V W (List.map (fun (k,c) => (k,-c)) xs) = -ev U V W xs from ih]
    ring

private theorem evSub (a b : Expr) :
    ev U V W (sub a b) = ev U V W a - ev U V W b := by
  rw [sub,evAdd,evNeg,sub_eq_add_neg]

private theorem evAtom (i j : Int) (b : Bool) (a : Int) :
    ev U V W (atom i j b a) = (a:F)*U^i*V^j*(if b then W else 1) := by
  simp [atom,ev,mon]
  ring

private theorem monProd (hu : U ≠ 0) (hv : V ≠ 0) (hw : W*W = -1-W)
    (i j i' j' : Int) (k k' : Bool) :
    (if k && k' then
     (-1:F)*mon U V W (i+i',j+j',true) + (-1:F)*mon U V W (i+i',j+j',false)
    else mon U V W (i+i',j+j',k || k')) =
    mon U V W (i,j,k)*mon U V W (i',j',k') := by
  cases k <;> cases k' <;> simp [mon,zpow_add₀ hu,zpow_add₀ hv]
  · ring
  · ring
  · ring
  · calc
      _ = (U^i * U^i') * (V^j * V^j') * (-1-W) := by ring
      _ = _ := by rw [← hw]; ring

private theorem evRow (hu : U ≠ 0) (hv : V ≠ 0) (hw : W*W = -1-W)
    (i j : Int) (k : Bool) (x : Int) (b a : Expr) :
    ev U V W (b.foldl (fun r ((i',j',k'),y) =>
      if k && k' then collect (i+i',j+j',true) (-x*y) (collect (i+i',j+j',false) (-x*y) r)
      else collect (i+i',j+j',k || k') (x*y) r) a) =
    ev U V W a + (x:F)*mon U V W (i,j,k)*ev U V W b := by
  induction b generalizing a with
  | nil => simp [ev]
  | cons p xs ih =>
    obtain ⟨⟨i',j',k'⟩,y⟩ := p
    simp only [List.foldl_cons,ih,ev]
    have H := monProd U V W hu hv hw i j i' j' k k'
    split
    · rename_i h
      rw [ite_eq_left h] at H
      simp only [evCollect,Int.cast_mul,Int.cast_neg]
      linear_combination (x:F)*(y:F)*H
    · rename_i h
      rw [ite_eq_right h] at H
      simp only [evCollect,Int.cast_mul]
      linear_combination (x:F)*(y:F)*H

private theorem evMulFold (hu : U ≠ 0) (hv : V ≠ 0) (hw : W*W = -1-W)
    (a b init : Expr) :
    ev U V W (a.foldl (fun t ((i,j,k),x) =>
    b.foldl (fun r ((i',j',k'),y) =>
      if k && k' then
        collect (i+i',j+j',true) (-x*y) (collect (i+i',j+j',false) (-x*y) r)
      else collect (i+i',j+j',k || k') (x*y) r) t) init) =
    ev U V W init + ev U V W a * ev U V W b := by
  induction a generalizing init with
  | nil => simp [ev]
  | cons p xs ih =>
    obtain ⟨⟨i,j,k⟩,x⟩ := p
    simp only [List.foldl_cons,ih,evRow U V W hu hv hw,ev]
    ring

private theorem evMul (hu : U ≠ 0) (hv : V ≠ 0) (hw : W*W = -1-W) (a b : Expr) :
    ev U V W (mul a b) = ev U V W a * ev U V W b := by
  unfold mul
  rw [evMulFold U V W hu hv hw]
  simp [ev]


private theorem monStar (hu : star U = U⁻¹) (hv : star V = V⁻¹)
    (hw : star W = -1-W) (i j : Int) (k : Bool) :
    (if k then
     (-1:F)*mon U V W (-i,-j,true) + (-1:F)*mon U V W (-i,-j,false)
    else mon U V W (-i,-j,false)) = star (mon U V W (i,j,k)) := by
  cases k <;>
    simp [mon,star_mul,star_zpow₀,hu,hv,hw,inv_zpow,zpow_neg] <;> ring

private theorem evStarFold (hu : star U = U⁻¹) (hv : star V = V⁻¹)
    (hw : star W = -1-W) (a init : Expr) :
    ev U V W (a.foldl (fun t ((i,j,k),x) =>
      if k then collect (-i,-j,true) (-x) (collect (-i,-j,false) (-x) t)
      else collect (-i,-j,false) x t) init) =
    ev U V W init + star (ev U V W a) := by
  induction a generalizing init with
  | nil => simp [ev]
  | cons p xs ih =>
    obtain ⟨⟨i,j,k⟩,x⟩ := p
    have H := monStar U V W hu hv hw i j k
    cases k <;> simp only [List.foldl_cons,ih,ite_true,ite_false,Bool.false_eq_true,evCollect,
      Int.cast_neg,ev,star_add,star_mul,star_intCast] at H ⊢
    · linear_combination (x:F)*H
    · linear_combination (x:F)*H

private theorem evStar (hu : star U = U⁻¹) (hv : star V = V⁻¹)
    (hw : star W = -1-W) (a : Expr) :
    ev U V W (MUB.EqualSpokeFourier.formStar a) = star (ev U V W a) := by
  unfold MUB.EqualSpokeFourier.formStar
  rw [evStarFold U V W hu hv hw]
  simp [ev]

private theorem evCon (a : Int) : ev U V W (con a) = (a:F) := by
  simp [con,evAtom]

private theorem evU : ev U V W u = U := by simp [u,evAtom]
private theorem evV : ev U V W v = V := by simp [v,evAtom]
private theorem evW : ev U V W w = W := by simp [w,evAtom]

/-- The staged certificate evaluated at actual unit-circle spoke phases. -/
private theorem physical_residual_factor (hu : U ≠ 0) (hv : V ≠ 0)
    (huStar : star U = U⁻¹) (hvStar : star V = V⁻¹)
    (hw2 : W*W = -1-W) (hwStar : star W = -1-W) :
    let Z0 := 1 + U + V
    let Z1 := 1 + U*W + V*(W*W)
    let Z2 := 1 + U*(W*W) + V*W
    let A (z : F) := 6-z*star z
    let B (z : F) := z*z
    let C := A Z0*A Z1 + A Z1*A Z2 + A Z2*A Z0 +
      (B Z0*star (B Z1) + B Z1*star (B Z2) + B Z2*star (B Z0))
    let L := B Z0*A Z1 + B Z1*A Z2 + B Z2*A Z0
    let M := A Z0*star (B Z1) + A Z1*star (B Z2) + A Z2*star (B Z0)
    let Δ := L*star L-M*star M
    let N := M*star C-star L*C
    N*star N-Δ*Δ = 8748 * U^(-6:Int) * V^(-6:Int) *
      ((U*(U*U)-V*(V*V))*(U*(U*U)-V*(V*V)) *
        (((U*V-1)*(U*V-1)) *
          (((U*V)*(U*V) + 4*(U*V) + 1)*((U*V)*(U*V) + 4*(U*V) + 1)))) := by
  have H := congrArg (ev U V W) certifiedResidual
  dsimp only [ev] at H
  simp only [residual,factored,n,delta,norm,sq,sum3,c,l,m,b0,b1,b2,a0,a1,a2,
    z0,z1,z2,cube,evSub,evMul U V W hu hv hw2,evStar U V W huStar hvStar hwStar,
    evAdd,evCon,evU,evV,evW,evAtom] at H
  have hh := sub_eq_zero.mp H
  dsimp only
  -- Associativity is the only change to the polynomial operations checked above.
  simpa only [add_assoc,Int.cast_ofNat,Int.cast_one,Bool.false_eq_true,if_false,mul_one,one_mul,mul_assoc] using hh

private theorem cramerZero (C L M η : F)
    (hη : η*star η = 1) (he : C+L*η+M*star η = 0) :
    let Δ := L*star L-M*star M
    let N := M*star C-star L*C
    N*star N-Δ*Δ=0 := by
  dsimp only
  have hc := congrArg star he
  simp only [star_add,star_mul,star_star,star_zero] at hc
  have hn : M*star C-star L*C = (L*star L-M*star M)*η := by
    linear_combination M*hc-star L*he
  rw [hn,star_mul]
  simp only [star_sub,star_mul,star_star]
  linear_combination (L*star L-M*star M)^2*hη

private theorem complex_unit_no_third_factor (t : ℂ) (h : t*star t = 1) :
    t*t+4*t+1 ≠ 0 := by
  intro he
  have hn := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.one_re] at hn

  have hre : (t+4+star t).re = 0 := by
    have h' : t+4+star t=0 := by
      calc
        t+4+star t=(t*t+4*t+1)*star t := by linear_combination -(t+4)*h
        _=0 := by simp [he]
    rw [h',Complex.zero_re]
  have h4 : (4:ℂ).re = (4:ℝ) := rfl
  simp only [Complex.add_re,h4,Complex.star_def,Complex.conj_re] at hre
  nlinarith only [hre,hn,sq_nonneg t.im]

/-- A true cyclic autocorrelation zero forces a repeated Fourier sector or
the real-mode branch. No Cramer determinant nonvanishing is assumed. -/
private theorem physical_feasible_degeneracy (U V W η : ℂ) (hu : U ≠ 0) (hv : V ≠ 0)
    (huStar : star U = U⁻¹) (hvStar : star V = V⁻¹)
    (hw2 : W*W = -1-W) (hwStar : star W = -1-W)
    (hη : η*star η = 1) :
    let Z0 := 1 + U + V
    let Z1 := 1 + U*W + V*(W*W)
    let Z2 := 1 + U*(W*W) + V*W
    let A (z : ℂ) := 6-z*star z
    let B (z : ℂ) := z*z
    let C := A Z0*A Z1 + A Z1*A Z2 + A Z2*A Z0 +
      (B Z0*star (B Z1) + B Z1*star (B Z2) + B Z2*star (B Z0))
    let L := B Z0*A Z1 + B Z1*A Z2 + B Z2*A Z0
    let M := A Z0*star (B Z1) + A Z1*star (B Z2) + A Z2*star (B Z0)
    C+L*η+M*star η=0 → U^3=V^3 ∨ U*V=1 := by
  dsimp only
  intro h
  have hzero := cramerZero _ _ _ η hη h
  have fact := physical_residual_factor U V W hu hv huStar hvStar hw2 hwStar
  dsimp only at fact
  rw [hzero] at fact
  have ne0 : (8748 : ℂ)*U^(-6:Int)*V^(-6:Int) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ hu)) (zpow_ne_zero _ hv)
  have z := (mul_eq_zero.mp fact.symm).resolve_left ne0
  have hunit : (U*V)*star (U*V)=1 := by
    rw [star_mul,huStar,hvStar]
    calc
      _ = (U*U⁻¹)*(V*V⁻¹) := by ring
      _ = 1 := by simp [hu,hv]
  have hthird := complex_unit_no_third_factor (U*V) hunit
  simp only [mul_eq_zero,or_assoc] at z
  rcases z with h | h | h | h | h | h
  · left; have hh := sub_eq_zero.mp h; linear_combination hh
  · left; have hh := sub_eq_zero.mp h; linear_combination hh
  · right; exact sub_eq_zero.mp h
  · right; exact sub_eq_zero.mp h
  · exact (hthird h).elim
  · exact (hthird h).elim

private theorem fourier_cube_collision (u v w : ℂ) (hw : w*w = -1-w)
    (h : u^3 = v^3) :
    let a := 1+u+v
    let b := 1+u*w+v*(w*w)
    let c := 1+u*(w*w)+v*w
    a=b ∨ b=c ∨ c=a := by
  dsimp only
  have hw3 : w*(w*w)=1 := by
    calc
      w*(w*w)= w*(-1-w) := by rw [hw]
      _=1 := by linear_combination -hw
  have hws : w+w*w=-1 := by linear_combination hw
  have factor : (u-w*v)*(u-(w*w)*v)=u^2+u*v+v^2 := by
    calc
      _ = u^2-(w+w*w)*(u*v)+(w*(w*w))*v^2 := by ring
      _ = _ := by rw [hws,hw3]; ring
  have z : (u-v)*((u-w*v)*(u-(w*w)*v))=0 := by
    rw [factor]
    linear_combination h
  simp only [mul_eq_zero,sub_eq_zero,or_assoc] at z
  rcases z with rfl | h | h
  · right; left; ring
  · right; right
    rw [h]
    linear_combination v*hw3
  · left
    rw [h]
    linear_combination -v*hw3

private theorem fourier_real_mode (u v w : ℂ) (hu : u ≠ 0)
    (huStar : star u = u⁻¹) (hw : w*w = -1-w)
    (hwStar : star w = -1-w) (h : u*v=1) :
    let a := 1+u+v
    let b := 1+u*w+v*(w*w)
    let c := 1+u*(w*w)+v*w
    star a=a ∧ star b=b ∧ star c=c := by
  dsimp only
  have hv : star u=v := by
    rw [huStar]
    calc
      u⁻¹ = u⁻¹*(u*v) := by rw [h,mul_one]
      _ = (u⁻¹*u)*v := by ring
      _ = v := by simp [hu]
  have hvStar : star v=u := by rw [←hv,star_star]
  have hwStar' : star w=w*w := hwStar.trans hw.symm
  have hwSqStar : star (w*w)=w := by rw [←hwStar',star_star]
  simp only [star_add,star_mul,star_one,hv,hvStar,hwStar',hwSqStar]
  exact ⟨by ring,by ring,by ring⟩

private theorem physical_feasible_fourier (U V W η : ℂ) (hu : U ≠ 0) (hv : V ≠ 0)
    (huStar : star U = U⁻¹) (hvStar : star V = V⁻¹)
    (hw2 : W*W = -1-W) (hwStar : star W = -1-W)
    (hη : η*star η = 1) :
    let Z0 := 1 + U + V
    let Z1 := 1 + U*W + V*(W*W)
    let Z2 := 1 + U*(W*W) + V*W
    let A (z : ℂ) := 6-z*star z
    let B (z : ℂ) := z*z
    let C := A Z0*A Z1 + A Z1*A Z2 + A Z2*A Z0 +
      (B Z0*star (B Z1) + B Z1*star (B Z2) + B Z2*star (B Z0))
    let L := B Z0*A Z1 + B Z1*A Z2 + B Z2*A Z0
    let M := A Z0*star (B Z1) + A Z1*star (B Z2) + A Z2*star (B Z0)
    C+L*η+M*star η=0 →
    (Z0=Z1 ∨ Z1=Z2 ∨ Z2=Z0) ∨
    (star Z0=Z0 ∧ star Z1=Z1 ∧ star Z2=Z2) := by
  dsimp only
  intro h
  rcases physical_feasible_degeneracy U V W η hu hv huStar hvStar hw2 hwStar hη h with h | h
  · exact Or.inl (fourier_cube_collision U V W hw2 h)
  · exact Or.inr (fourier_real_mode U V W hu huStar hw2 hwStar h)

private theorem phaseAutocorr (A0 A1 A2 B0 B1 B2 η : ℂ)
    (h0 : star A0=A0) (h1 : star A1=A1) (h2 : star A2=A2)
    (hη : η*star η=1) :
    let x0 := A0+η*B0
    let x1 := A1+η*B1
    let x2 := A2+η*B2
    x0*star x1+x1*star x2+x2*star x0 =
      (A0*A1+A1*A2+A2*A0+(B0*star B1+B1*star B2+B2*star B0))+
      (B0*A1+B1*A2+B2*A0)*η+
      (A0*star B1+A1*star B2+A2*star B0)*star η := by
  dsimp only
  simp only [star_add,star_mul,h0,h1,h2]
  linear_combination (B0*star B1+B1*star B2+B2*star B0)*hη

private theorem scaledAutocorr (a b c : ℂ) :
    (6*a)*star (6*b)+(6*b)*star (6*c)+(6*c)*star (6*a) =
      36*(a*star b+b*star c+c*star a) := by
  simp only [star_mul,star_ofNat]
  ring

/-- Physical complementary amplitudes are normalized by one common γ, with
|γ|²=1/6. One genuine cyclic autocorrelation zero of the actual mixed spoke
forces a repeated normalized Fourier entry or a real Fourier triple. -/
theorem normalized_spoke_autocorrelation (U V W γ phase : ℂ)
    (hu : U ≠ 0) (hv : V ≠ 0)
    (huStar : star U = U⁻¹) (hvStar : star V = V⁻¹)
    (hw2 : W*W = -1-W) (hwStar : star W = -1-W)
    (hg : γ*star γ=1/6) (hl : phase*star phase=1) :
    let Z0 := 1 + U + V
    let Z1 := 1 + U*W + V*(W*W)
    let Z2 := 1 + U*(W*W) + V*W
    let A (z : ℂ) := 6-z*star z
    let B (z : ℂ) := z*z
    let mix (Z : ℂ) := 1-(γ*Z)*star (γ*Z)+phase*((γ*Z)*(γ*Z))
    mix Z0*star (mix Z1)+mix Z1*star (mix Z2)+mix Z2*star (mix Z0)=0 →
    (Z0=Z1 ∨ Z1=Z2 ∨ Z2=Z0) ∨
    (star Z0=Z0 ∧ star Z1=Z1 ∧ star Z2=Z2) := by
  dsimp only
  intro h
  let A (z : ℂ) := 6-z*star z
  let B (z : ℂ) := z*z
  let η : ℂ := 6*phase*(γ*γ)
  have hη : η*star η=1 := by
    dsimp only [η]
    simp only [star_mul,star_ofNat]
    calc
      _ = 36*(phase*star phase)*(γ*star γ)^2 := by ring
      _ = 1 := by rw [hg,hl]; norm_num
  let mix (Z : ℂ) := 1-(γ*Z)*star (γ*Z)+phase*((γ*Z)*(γ*Z))
  have hm (z : ℂ) : A z+η*B z=6*mix z := by
    dsimp only [A,B,η,mix]
    simp only [star_mul]
    linear_combination (6*z*star z)*hg
  have hA (z : ℂ) : star (A z)=A z := by
    simp only [A,star_sub,star_mul,star_star,star_ofNat]
  apply physical_feasible_fourier U V W η hu hv huStar hvStar hw2 hwStar hη
  rw [←phaseAutocorr _ _ _ _ _ _ η (hA _) (hA _) (hA _) hη]
  rw [hm,hm,hm,scaledAutocorr]
  rw [show mix (1+U+V)*star (mix (1+U*W+V*(W*W)))+
    mix (1+U*W+V*(W*W))*star (mix (1+U*(W*W)+V*W))+
    mix (1+U*(W*W)+V*W)*star (mix (1+U+V))=0 from h,mul_zero]

#print axioms physical_residual_factor
#print axioms physical_feasible_fourier
#print axioms normalized_spoke_autocorrelation

end Semantic

end MUB.EqualSpokeFourier
