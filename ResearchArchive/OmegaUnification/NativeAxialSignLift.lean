/- GID: D5/S3/Quantum/AURICOmega/NativeAxialSignLift
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeAxialSignLift
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact native integral axial words and the obstruction to a multiplicative signed lift. -/

module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaInit.Data.Bool
public import OmegaInit.Data.Int.Order
public import OmegaMath.Algebra.Quaternion

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.NativeAxialSignLift

open Omega Omega.Quaternion
open Omega.Quaternion.Polynomial (Coordinates Expr Values)


private def evalCoordinates (p : Coordinates) (v : Values) : Quaternion :=
  ⟨p.w.eval v, p.x.eval v, p.y.eval v, p.z.eval v⟩

private def inputValues (q : Quaternion) : Values :=
  .cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))

private def h : Coordinates := ⟨.one, .one, .one, .one⟩
private def ppn : Coordinates := ⟨.one, .one, .one, .neg .one⟩
private def npp : Coordinates := ⟨.one, .neg .one, .one, .one⟩
private def pnp : Coordinates := ⟨.one, .one, .neg .one, .one⟩

private theorem coordinates_sound (p r : Coordinates) (v : Values)
    (hw : Eq p.w.normalize r.w.normalize) (hx : Eq p.x.normalize r.x.normalize)
    (hy : Eq p.y.normalize r.y.normalize) (hz : Eq p.z.normalize r.z.normalize) :
    Eq (evalCoordinates p v) (evalCoordinates r v) :=
  Quaternion.ext (p.w.sound r.w v hw) (p.x.sound r.x v hx)
    (p.y.sound r.y v hy) (p.z.sound r.z v hz)

private def closedNumerator (l r : Coordinates) (a : Coordinates) : Coordinates :=
  (l.mul a).mul r.conj

private def fourTimes (a : Coordinates) : Coordinates :=
  let two : Expr := .add .one .one
  a.scale (two.mul two)

def address30030 (q : Quaternion) : Quaternion := ⟨q.w, q.z, q.x, q.y⟩
def address1 (q : Quaternion) : Quaternion := ⟨q.w, q.y, q.z, q.x⟩
def address6 (q : Quaternion) : Quaternion := ⟨q.y.neg, q.w, q.x.neg, q.z⟩
def address15 (q : Quaternion) : Quaternion := ⟨q.z.neg, q.x, q.w, q.y.neg⟩
def address10 (q : Quaternion) : Quaternion := ⟨q.x.neg, q.z.neg, q.y, q.w⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem closed_addresses (q : Quaternion) :
    And (Eq (scale (Int.two.mul Int.two) (address30030 q)) (((⟨Int.one, Int.one, Int.one, Int.one⟩ : Quaternion).mul q).mul
      ⟨Int.one, Int.one.neg, Int.one.neg, Int.one.neg⟩))
    (And (Eq (scale (Int.two.mul Int.two) (address1 q)) (((⟨Int.one, Int.one.neg, Int.one.neg, Int.one.neg⟩ : Quaternion).mul q).mul
      ⟨Int.one, Int.one, Int.one, Int.one⟩))
    (And (Eq (scale (Int.two.mul Int.two) (address6 q)) (((⟨Int.one, Int.one, Int.one, Int.one.neg⟩ : Quaternion).mul q).mul
      ⟨Int.one, Int.one, Int.one, Int.one⟩))
    (And (Eq (scale (Int.two.mul Int.two) (address15 q)) (((⟨Int.one, Int.one.neg, Int.one, Int.one⟩ : Quaternion).mul q).mul
      ⟨Int.one, Int.one, Int.one, Int.one⟩))
    (Eq (scale (Int.two.mul Int.two) (address10 q)) (((⟨Int.one, Int.one, Int.one.neg, Int.one⟩ : Quaternion).mul q).mul
      ⟨Int.one, Int.one, Int.one, Int.one⟩))))) :=
  let a := Coordinates.variables Nat.zero
  let v := inputValues q
  ⟨ coordinates_sound (fourTimes ⟨a.w, a.z, a.x, a.y⟩) (closedNumerator h h a) v rfl rfl rfl rfl,
    coordinates_sound (fourTimes ⟨a.w, a.y, a.z, a.x⟩) (closedNumerator h.conj h.conj a) v rfl rfl rfl rfl,
    coordinates_sound (fourTimes ⟨a.y.neg, a.w, a.x.neg, a.z⟩) (closedNumerator ppn h.conj a) v rfl rfl rfl rfl,
    coordinates_sound (fourTimes ⟨a.z.neg, a.x, a.w, a.y.neg⟩) (closedNumerator npp h.conj a) v rfl rfl rfl rfl,
    coordinates_sound (fourTimes ⟨a.x.neg, a.z.neg, a.y, a.w⟩) (closedNumerator pnp h.conj a) v rfl rfl rfl rfl ⟩

private def pI : Coordinates := ⟨.zero, .one, .zero, .zero⟩
private def pJ : Coordinates := ⟨.zero, .zero, .one, .zero⟩
private def pK : Coordinates := ⟨.zero, .zero, .zero, .one⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem axial_words (q : Quaternion) :
    And (Eq (address1 (address30030 q)) q)
    (And (Eq (address6 (address30030 q)) ((Quaternion.mk Int.zero Int.one Int.zero Int.zero).mul q))
    (And (Eq (address15 (address30030 q)) ((Quaternion.mk Int.zero Int.zero Int.one Int.zero).mul q))
      (Eq (address10 (address30030 q)) ((Quaternion.mk Int.zero Int.zero Int.zero Int.one).mul q)))) :=
  let a := Coordinates.variables Nat.zero
  let v := inputValues q
  ⟨ rfl,
    coordinates_sound ⟨a.x.neg, a.w, a.z.neg, a.y⟩ (pI.mul a) v rfl rfl rfl rfl,
    coordinates_sound ⟨a.y.neg, a.z, a.w, a.x.neg⟩ (pJ.mul a) v rfl rfl rfl rfl,
    coordinates_sound ⟨a.z.neg, a.y.neg, a.x, a.w⟩ (pK.mul a) v rfl rfl rfl rfl ⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The three-letter literal reversal gives opposite signed outputs on every
integer input, with address 10 serving as the signed reference. -/
theorem native_literal_reversal (q : Quaternion) :
    And (Eq (address6 (address30030 (address15 q))) (address10 q))
      (Eq (address15 (address30030 (address6 q))) (address10 q).neg) :=
  let a := Coordinates.variables Nat.zero
  let v := inputValues q
  And.intro
    (coordinates_sound ⟨a.x.neg, a.z.neg, a.y.neg.neg, a.w⟩
      ⟨a.x.neg, a.z.neg, a.y, a.w⟩ v rfl rfl rfl rfl)
    (coordinates_sound ⟨a.x.neg.neg, a.z, a.y.neg, a.w.neg⟩
      ⟨a.x.neg.neg, a.z.neg.neg, a.y.neg, a.w.neg⟩ v rfl rfl rfl rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem noMultiplicativeSignLift (s : Bool → Bool → Quaternion)
    (fiberOne : Or (Eq (s Bool.false Bool.false) Quaternion.one)
      (Eq (s Bool.false Bool.false) (scale Int.one.neg Quaternion.one)))
    (fiberI :
      let i : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
      Or (Eq (s Bool.true Bool.false) i)
        (Eq (s Bool.true Bool.false) (scale Int.one.neg i)))
    (mul_s : ∀ a b c d : Bool,
      Eq ((s a b).mul (s c d)) (s (Bool.xor a c) (Bool.xor b d))) :
    False :=
  let i : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
  have signedSquare (q : Quaternion) :
      Eq ((scale Int.one.neg q).mul (scale Int.one.neg q)) (q.mul q) :=
    have coefficient : Eq (Int.one.neg.mul Int.one.neg) Int.one :=
      (Int.neg_mul_neg Int.one Int.one).trans (Int.one_mul Int.one)
    (scale_mul_left Int.one.neg q (scale Int.one.neg q)).trans
      ((congrArg (scale Int.one.neg) (scale_mul_right Int.one.neg q q)).trans
        ((scale_mul (q.mul q) Int.one.neg Int.one.neg).trans
          ((congrArg (fun k : Int => scale k (q.mul q)) coefficient).trans
            (scale_one (q.mul q)))))
  have squareAtIdentity (a b : Bool) (q : Quaternion)
      (fiber : Or (Eq (s a b) q) (Eq (s a b) (scale Int.one.neg q))) :
      Eq (q.mul q) (s Bool.false Bool.false) :=
    have square : Eq ((s a b).mul (s a b)) (q.mul q) :=
      fiber.elim
        (fun h => congrArg (fun r : Quaternion => r.mul r) h)
        (fun h => (congrArg (fun r : Quaternion => r.mul r) h).trans (signedSquare q))
    square.symm.trans
      ((mul_s a b a b).trans (Eq.map₂ s (Bool.xor_self a) (Bool.xor_self b)))
  have oneSquare : Eq (Quaternion.one.mul Quaternion.one) Quaternion.one :=
    (scalar_mul Int.one Quaternion.one).trans (scale_one Quaternion.one)
  have iSquare : Eq (i.mul i) (scalar Int.one.neg) := rfl
  have clash : Eq (scalar Int.one.neg) Quaternion.one :=
    iSquare.symm.trans
      ((squareAtIdentity Bool.true Bool.false i fiberI).trans
        ((squareAtIdentity Bool.false Bool.false Quaternion.one fiberOne).symm.trans
          oneSquare))
  Nat.succ_ne_zero Nat.zero (congrArg (fun q : Quaternion => q.w.toNat) clash.symm)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The exact integer score against the native reference changes only sign. -/
theorem three_letter_signed_dots (q : Quaternion) :
    let r := address10 q
    And (Eq ((address6 (address30030 (address15 q))).dot r) (q.dot q))
      (Eq ((address15 (address30030 (address6 q))).dot r) (q.dot q).neg) :=
  let r := address10 q
  let a := Coordinates.variables Nat.zero
  let p : Coordinates := ⟨a.x.neg, a.z.neg, a.y, a.w⟩
  let v := inputValues q
  have selfDot : Eq (r.dot r) (q.dot q) :=
    (p.dot p).sound (a.dot a) v rfl
  have negScale (t : Int) : Eq t.neg (Int.one.neg.mul t) :=
    ((Int.neg_mul Int.one t).trans (congrArg Int.neg (Int.one_mul t))).symm
  have negEq : Eq r.neg (scale Int.one.neg r) :=
    Quaternion.ext (negScale r.w) (negScale r.x) (negScale r.y) (negScale r.z)
  And.intro
    ((congrArg (fun t : Quaternion => t.dot r) (native_literal_reversal q).left).trans selfDot)
    ((congrArg (fun t : Quaternion => t.dot r) ((native_literal_reversal q).right.trans negEq)).trans
      ((dot_scale Int.one.neg r r).trans
        ((congrArg (fun n : Int => Int.one.neg.mul n) selfDot).trans (negScale (q.dot q)).symm)))

def address26 (q : Quaternion) : Quaternion := ⟨q.z, q.w, q.y, q.x⟩
def address55 (q : Quaternion) : Quaternion := ⟨q.y, q.x, q.z, q.w⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The two additional native addresses with the exact spinor numerators. -/
theorem closed_pell_addresses (q : Quaternion) :
    And (Eq (scale (Int.two.mul Int.two) (address26 q))
      (((⟨Int.one, Int.one, Int.one.neg, Int.one.neg⟩ : Quaternion).mul q).mul
        ⟨Int.one, Int.one, Int.one, Int.one.neg⟩))
    (Eq (scale (Int.two.mul Int.two) (address55 q))
      (((⟨Int.one, Int.one.neg, Int.one.neg, Int.one⟩ : Quaternion).mul q).mul
        ⟨Int.one, Int.one, Int.one.neg, Int.one⟩)) :=
  let a := Coordinates.variables Nat.zero
  let v := inputValues q
  let left26 : Coordinates := ⟨.one, .one, .neg .one, .neg .one⟩
  let right26 : Coordinates := ⟨.one, .neg .one, .neg .one, .one⟩
  let left55 : Coordinates := ⟨.one, .neg .one, .neg .one, .one⟩
  let right55 : Coordinates := ⟨.one, .neg .one, .one, .neg .one⟩
  And.intro
    (coordinates_sound (fourTimes ⟨a.z, a.w, a.y, a.x⟩)
      (closedNumerator left26 right26 a) v rfl rfl rfl rfl)
    (coordinates_sound (fourTimes ⟨a.y, a.x, a.z, a.w⟩)
      (closedNumerator left55 right55 a) v rfl rfl rfl rfl)

/-- The two-leg word and the direct word agree globally as signed maps. -/
theorem pell_word_composition (q : Quaternion) :
    Eq (address10 (address55 (address26 (address1 q))))
      (address10 (address26 q)) := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- On the Pell shell the whole-word arcs attain the arithmetic equality case:
all three squared norms are h², adjacent overlaps are h²−1, and the outer
endpoint overlap is h²−2. The literal words give the displayed endpoint states. -/
theorem pell_shell_witness (h t : Int)
    (shell : Eq (Int.square h) (Int.one.add (Int.two.mul (Int.square t)))) :
    let x : Quaternion := ⟨Int.zero, Int.one, t, t⟩
    let y : Quaternion := ⟨Int.one, Int.zero, t, t⟩
    let z : Quaternion := ⟨Int.zero, Int.one.neg, t, t⟩
    let n := Int.square h
    And (Eq (address26 (address1 x)) y)
    (And (Eq (address10 (address55 y)) z)
    (And (Eq (address10 (address26 x)) z)
    (And (Eq (x.dot x) n) (And (Eq (y.dot y) n) (And (Eq (z.dot z) n)
    (And (Eq (x.dot y) (n.sub Int.one))
    (And (Eq (y.dot z) (n.sub Int.one)) (Eq (x.dot z) (n.sub Int.two))))))))) :=
  let T := Expr.var Nat.zero
  let X : Coordinates := ⟨.zero, .one, T, T⟩
  let Y : Coordinates := ⟨.one, .zero, T, T⟩
  let Z : Coordinates := ⟨.zero, .neg .one, T, T⟩
  let N := Expr.one.add (Expr.one.double.mul T.sq)
  let v := Values.cons t .nil
  ⟨rfl, rfl, rfl,
    ((X.dot X).sound N v rfl).trans shell.symm,
    ((Y.dot Y).sound N v rfl).trans shell.symm,
    ((Z.dot Z).sound N v rfl).trans shell.symm,
    ((X.dot Y).sound (N.sub .one) v rfl).trans (congrArg (fun a : Int => a.sub Int.one) shell.symm),
    ((Y.dot Z).sound (N.sub .one) v rfl).trans (congrArg (fun a : Int => a.sub Int.one) shell.symm),
    ((X.dot Z).sound (N.sub Expr.one.double) v rfl).trans
      (congrArg (fun a : Int => a.sub Int.two) shell.symm)⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Every directed two-address word on the Pell triple has an exact integer
prefix overlap. Their individual instruction clocks therefore need not match
those of the complete endpoint arcs. -/
theorem pell_prefix_overlaps (t : Int) :
    let x : Quaternion := ⟨Int.zero, Int.one, t, t⟩
    let y : Quaternion := ⟨Int.one, Int.zero, t, t⟩
    let z : Quaternion := ⟨Int.zero, Int.one.neg, t, t⟩
    let a := address1 x
    let b := address55 y
    let c := address26 x
    let u := (Int.square t).add (Int.two.mul t)
    let v := (Int.square t).add t
    And (Eq (x.dot a) u) (And (Eq (a.dot y) v)
    (And (Eq (y.dot b) u) (And (Eq (b.dot z) v)
    (And (Eq (x.dot c) v) (Eq (c.dot z) v))))) :=
  let T := Expr.var Nat.zero
  let X : Coordinates := ⟨.zero, .one, T, T⟩
  let Y : Coordinates := ⟨.one, .zero, T, T⟩
  let Z : Coordinates := ⟨.zero, .neg .one, T, T⟩
  let A : Coordinates := ⟨.zero, T, T, .one⟩
  let B : Coordinates := ⟨T, .zero, T, .one⟩
  let U := T.sq.add (Expr.one.double.mul T)
  let V := T.sq.add T
  let v := Values.cons t .nil
  ⟨(X.dot A).sound U v rfl, (A.dot Y).sound V v rfl,
    (Y.dot B).sound U v rfl, (B.dot Z).sound V v rfl,
    (X.dot B).sound V v rfl, (B.dot Z).sound V v rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The Pell update preserves the exact norm relation used by the native
rational-unit witness. -/
theorem pell_step_preserves (h t : Int)
    (shell : Eq (Int.square h) (Int.one.add (Int.two.mul (Int.square t)))) :
    let three := Int.one.add Int.two
    let four := Int.two.mul Int.two
    let hNext := (three.mul h).add (four.mul t)
    let tNext := (Int.two.mul h).add (three.mul t)
    Eq (Int.square hNext) (Int.one.add (Int.two.mul (Int.square tNext))) :=
  let H := Expr.var Nat.zero
  let T := Expr.var Nat.one
  let Two := Expr.one.double
  let Three := Expr.one.add Two
  let Four := Two.mul Two
  let HNext := (Three.mul H).add (Four.mul T)
  let TNext := (Two.mul H).add (Three.mul T)
  let target := Expr.one.add (Two.mul T.sq)
  let v := Values.cons h (.cons t .nil)
  Int.sub_eq_zero.mp (((HNext.sq.sub (Expr.one.add (Two.mul TNext.sq))).sound
    (H.sq.sub target) v rfl).trans
      ((congrArg (fun a : Int => a.sub (Int.one.add (Int.two.mul (Int.square t)))) shell).trans
        (Int.sub_self (Int.one.add (Int.two.mul (Int.square t))))))

private def pellTwo : Nat := Nat.zero.succ.succ
private def pellThree : Nat := pellTwo.succ
private def pellFour : Nat := pellThree.succ

def pellSequence (n : Nat) : Prod Nat Nat :=
  let two := Nat.zero.succ.succ
  let three := two.succ
  let four := three.succ
  Nat.rec (Prod.mk three two)
    (fun _ p =>
      Prod.mk ((three.mul p.fst).add (four.mul p.snd))
        ((two.mul p.fst).add (three.mul p.snd))) n

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
theorem pell_sequence_shell (n : Nat) :
    Eq (Int.square (Int.ofNat (pellSequence n).fst))
      (Int.one.add (Int.two.mul (Int.square (Int.ofNat (pellSequence n).snd)))) :=
  Nat.rec (motive := fun k =>
    Eq (Int.square (Int.ofNat (pellSequence k).fst))
      (Int.one.add (Int.two.mul (Int.square (Int.ofNat (pellSequence k).snd)))))
    rfl
    (fun k ih =>
      pell_step_preserves (Int.ofNat (pellSequence k).fst)
        (Int.ofNat (pellSequence k).snd) ih) n

private theorem pell_lt_three_mul_add (a b : Nat) (positive : Nat.lt Nat.zero a) :
    Nat.lt a ((pellThree.mul a).add b) :=
  have oneLtThree : Nat.lt Nat.zero.succ pellThree :=
    Nat.le.step (Nat.le_refl pellTwo)
  have mulLt : Nat.lt (Nat.zero.succ.mul a) (pellThree.mul a) :=
    Nat.mul_lt_mul_of_pos_right (k := a) oneLtThree positive
  have ltTriple : Nat.lt a (pellThree.mul a) :=
    Eq.subst (motive := fun z => Nat.lt z (pellThree.mul a)) (Nat.one_mul a) mulLt
  Nat.lt_of_lt_of_le ltTriple (Nat.le_add_right (pellThree.mul a) b)

theorem pell_sequence_bounds (n : Nat) :
    And (Nat.lt n (pellSequence n).fst) (Nat.lt n (pellSequence n).snd) :=
  Nat.rec (motive := fun k =>
    And (Nat.lt k (pellSequence k).fst) (Nat.lt k (pellSequence k).snd))
    (And.intro
      (Nat.le.step (Nat.le.step (Nat.le_refl Nat.zero.succ)))
      (Nat.le.step (Nat.le_refl Nat.zero.succ)))
    (fun k ih =>
      let p := pellSequence k
      have oneLeIndex : Nat.le Nat.zero.succ k.succ := Nat.succ_le_succ (Nat.zero_le k)
      have hPositive : Nat.lt Nat.zero p.fst := Nat.le_trans oneLeIndex ih.left
      have tPositive : Nat.lt Nat.zero p.snd := Nat.le_trans oneLeIndex ih.right
      have hGrows : Nat.lt p.fst (pellSequence k.succ).fst :=
        pell_lt_three_mul_add p.fst (pellFour.mul p.snd) hPositive
      have tGrows : Nat.lt p.snd (pellSequence k.succ).snd :=
        Eq.subst (motive := Nat.lt p.snd)
          (Nat.add_comm (pellThree.mul p.snd) (pellTwo.mul p.fst))
          (pell_lt_three_mul_add p.snd (pellTwo.mul p.fst) tPositive)
      And.intro
        (Nat.lt_of_le_of_lt ih.left hGrows)
        (Nat.lt_of_le_of_lt ih.right tGrows)) n

theorem pell_sequence_beyond (bound : Nat) :
    let h := Int.ofNat (pellSequence bound).fst
    let t := Int.ofNat (pellSequence bound).snd
    And (Int.lt (Int.ofNat bound) h)
      (And (Int.lt (Int.ofNat bound) t)
        (Eq (Int.square h) (Int.one.add (Int.two.mul (Int.square t))))) :=
  And.intro (Int.ofNat_lt.mpr (pell_sequence_bounds bound).left)
    (And.intro (Int.ofNat_lt.mpr (pell_sequence_bounds bound).right)
      (pell_sequence_shell bound))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The product of the two consecutive positive overlaps of the canonical first
word is never a square at a positive even tail coordinate. The resulting exact
elapsed clock cannot occur on a returning two-step path on this integer shell. -/
theorem even_prefix_product_not_square (s w : Nat) :
    let t := s.succ.add s.succ
    let u := (t.mul t).add (t.add t)
    let v := (t.mul t).add t
    Not (Eq (u.mul v) (w.mul w)) :=
  let two := Nat.zero.succ.succ
  let four := two.add two
  let six := four.add two
  let seven := six.succ
  let eleven := seven.add four
  let twelve := six.add six
  let twenty := four.mul (four.succ)
  let k := s.succ
  let t := k.add k
  let u := (t.mul t).add (t.add t)
  let v := (t.mul t).add t
  let p := ((four.mul (s.mul s)).add (eleven.mul s)).add six
  let m := p.succ
  let gap := ((seven.mul (s.mul s)).add (twenty.mul s)).add twelve
  let S := Expr.var Nat.zero
  let K := S.add Expr.one
  let Two := Expr.one.double
  let Four := Two.double
  let Six := Four.add Two
  let Seven := Six.add Expr.one
  let Eleven := Seven.add Four
  let Twelve := Six.double
  let Twenty := Four.mul (Four.add Expr.one)
  let T := K.add K
  let U := T.sq.add (T.add T)
  let V := T.sq.add T
  let P := ((Four.mul S.sq).add (Eleven.mul S)).add Six
  let M := P.add Expr.one
  let Gap := ((Seven.mul S.sq).add (Twenty.mul S)).add Twelve
  let values := Values.cons (Int.ofNat s) .nil
  have low : Eq (u.mul v) ((p.mul p).add gap) :=
    Int.ofNat_inj.mp ((U.mul V).sound (P.sq.add Gap) values rfl)
  have high : Eq (m.mul m) ((u.mul v).add (k.mul k)) :=
    Int.ofNat_inj.mp (M.sq.sound ((U.mul V).add K.sq) values rfl)
  have gapPos : Nat.lt Nat.zero gap :=
    Nat.lt_of_lt_of_le (Nat.succ_le_succ (Nat.zero_le (twelve.pred)))
      (Nat.le_add_left twelve ((seven.mul (s.mul s)).add (twenty.mul s)))
  have kPos : Nat.lt Nat.zero k := Nat.succ_le_succ (Nat.zero_le s)
  have squarePos : Nat.lt Nat.zero (k.mul k) :=
    Nat.lt_of_le_of_lt (Nat.zero_le (Nat.zero.mul k)) (Nat.mul_lt_mul_of_pos_right kPos kPos)
  have lp : Nat.lt (p.mul p) (u.mul v) :=
    Eq.subst (motive := Nat.lt (p.mul p)) low.symm
      (Eq.subst (motive := fun a => Nat.lt a ((p.mul p).add gap)) (Nat.add_zero (p.mul p))
        (Nat.add_lt_add_left gapPos (p.mul p)))
  have hm : Nat.lt (u.mul v) (m.mul m) :=
    Eq.subst (motive := Nat.lt (u.mul v)) high.symm
      (Eq.subst (motive := fun a => Nat.lt a ((u.mul v).add (k.mul k))) (Nat.add_zero (u.mul v))
        (Nat.add_lt_add_left squarePos (u.mul v)))
  fun e =>
    have strict : Nat.lt p w := Nat.lt_of_not_ge (fun hw => Nat.not_lt_of_ge (Nat.mul_le_mul hw hw)
      (Eq.subst (motive := Nat.lt (p.mul p)) e lp))
    have bound : Nat.le m w := Nat.succ_le_of_lt strict
    Nat.not_lt_of_ge (Nat.mul_le_mul bound bound)
      (Eq.subst (motive := fun a => Nat.lt a (m.mul m)) e hm)

end D5.S3.Quantum.AURICOmega.NativeAxialSignLift
