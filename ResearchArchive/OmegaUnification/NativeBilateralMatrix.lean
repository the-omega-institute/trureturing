/- GID: D5/S3/Quantum/AURICOmega/NativeBilateralMatrix
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeBilateralMatrix
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact finite matrix shape certificate for all sixty-four native bilateral trigrams. -/

module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaInit.Data.Bool
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.DivMod.Bootstrap
import OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Algebra.Quaternion
public import OmegaMath.Matrix.Mat2.Hurwitz

noncomputable section

namespace D5.S3.Quantum.AURICOmega.NativeBilateralMatrix

open Omega
open Omega.Quaternion.Polynomial (Coordinates Values)

private def four : Nat := Nat.zero.succ.succ.succ.succ

private def inputs (q : Quaternion) (rest : Values) : Values :=
  .cons q.w (.cons q.x (.cons q.y (.cons q.z rest)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
public theorem bilateral_row_eval (a b q e : Quaternion) :
    Eq (((a.mul q).mul b.conj).dot e) (q.dot ((a.conj.mul e).mul b)) :=
  let v := inputs a (inputs b (inputs q (inputs e .nil)))
  let A := Coordinates.variables Nat.zero
  let B := Coordinates.variables four
  let Q := Coordinates.variables (four.add four)
  let E := Coordinates.variables ((four.add four).add four)
  (((A.mul Q).mul B.conj).dot E).sound (Q.dot ((A.conj.mul E).mul B)) v rfl

public def trigramCore (x y z : Bool) : Hurwitz.Core :=
  let negative : Hurwitz.Core :=
    Bool.rec (Bool.rec .nnn .nnp z) (Bool.rec .npn .npp z) y
  let positive : Hurwitz.Core :=
    Bool.rec (Bool.rec .pnn .pnp z) (Bool.rec .ppn .ppp z) y
  Bool.rec negative positive x

public def doubled (x y z : Bool) : Quaternion :=
  let q := (trigramCore x y z).doubled
  ⟨q.w, q.x, q.y, q.z⟩

/-- The even case checks a signed three-cycle with an even number of negative entries.
The odd case checks that every numerator entry is 2 or -2. -/
public def matrixShape (x y z r s t : Bool) : Bool :=
  let four := Nat.zero.succ.succ.succ.succ
  let i : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
  let j : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
  let k : Quaternion := ⟨Int.zero, Int.zero, Int.zero, Int.one⟩
  let andFour := fun a b c d : Bool => Bool.and a (Bool.and b (Bool.and c d))
  let allBasis := fun p : Quaternion → Bool => andFour (p Quaternion.one) (p i) (p j) (p k)
  let absSum := fun q : Quaternion => (q.w.natAbs.add q.x.natAbs).add (q.y.natAbs.add q.z.natAbs)
  let rowSum := fun q : Quaternion => q.dot ⟨Int.one, Int.one, Int.one, Int.one⟩
  let a := doubled x y z
  let b := doubled r s t
  let row := fun e : Quaternion => (a.conj.mul e).mul b
  let col := fun e : Quaternion => (a.mul e).mul b.conj
  let diagonal : Quaternion := ⟨(row Quaternion.one).w, (row i).x, (row j).y, (row k).z⟩
  let two := Int.two.natAbs
  let normSixteen := fun q : Quaternion => Nat.beq q.normSq (four.mul four)
  let signProduct :=
    ((rowSum (row Quaternion.one)).sign.mul (rowSum (row i)).sign).mul
      ((rowSum (row j)).sign.mul (rowSum (row k)).sign)
  let evenShape :=
    andFour
      (allBasis (fun e => Bool.and (normSixteen (row e)) (Nat.beq (absSum (row e)) four)))
      (allBasis (fun e => normSixteen (col e)))
      (normSixteen diagonal)
      (Nat.beq (signProduct.sub Int.one).natAbs Nat.zero)
  let oddShape := allBasis (fun e =>
    let q := row e
    andFour (Nat.beq q.w.natAbs two) (Nat.beq q.x.natAbs two)
      (Nat.beq q.y.natAbs two) (Nat.beq q.z.natAbs two))
  let odd := Bool.xor (Bool.xor (Bool.xor x r) (Bool.xor y s)) (Bool.xor z t)
  Bool.rec evenShape oddShape odd

private def allBits (f : Bool → Bool) : Bool := Bool.and (f .false) (f .true)

private theorem atBit {f : Bool → Bool} (h : Eq (allBits f) Bool.true) (b : Bool) :
    Eq (f b) Bool.true :=
  let both := Bool.and_eq_true_iff.mp h
  Bool.rec (motive := fun x => Eq (f x) Bool.true) both.left both.right b

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem allMatrixShapes :
    Eq (allBits (fun x => allBits (fun y => allBits (fun z =>
      allBits (fun r => allBits (fun s => allBits (matrixShape x y z r s))))))) Bool.true :=
  rfl

public theorem bilateral_matrix_shape (x y z r s t : Bool) :
    Eq (matrixShape x y z r s t) Bool.true :=
  atBit (atBit (atBit (atBit (atBit (atBit allMatrixShapes x) y) z) r) s) t

private def twoN : Nat := Nat.zero.succ.succ
private def fourI : Int := Int.ofNat four

private theorem addResidue {a b c d m : Int}
    (ha : Eq (a.emod m) (c.emod m)) (hb : Eq (b.emod m) (d.emod m)) :
    Eq ((a.add b).emod m) ((c.add d).emod m) :=
  (Int.add_emod a b m).trans
    ((congrArg (fun v : Int => v.emod m) (Eq.map₂ Int.add ha hb)).trans
      (Int.add_emod c d m).symm)

private theorem mulResidue {a b c d m : Int}
    (ha : Eq (a.emod m) (c.emod m)) (hb : Eq (b.emod m) (d.emod m)) :
    Eq ((a.mul b).emod m) ((c.mul d).emod m) :=
  (Int.mul_emod a b m).trans
    ((congrArg (fun v : Int => v.emod m) (Eq.map₂ Int.mul ha hb)).trans
      (Int.mul_emod c d m).symm)

private theorem modTwoCases (a : Int) :
    Or (Eq (a.emod Int.two) Int.zero) (Eq (a.emod Int.two) Int.one) :=
  have nonzero : Not (Eq Int.two Int.zero) :=
    fun h => Nat.succ_ne_zero Nat.zero.succ (Int.ofNat_inj.mp h)
  have positive : Int.zero.lt Int.two := Int.ofNat_lt.mpr Nat.zero_lt_two
  (Int.eq_ofNat_of_zero_le (Int.emod_nonneg a nonzero)).elim fun n hn =>
    have small : Nat.lt n twoN := Int.ofNat_lt.mp
      (Eq.subst (motive := fun v : Int => v.lt Int.two) hn (Int.emod_lt_of_pos a positive))
    have low : Eq (Nat.mod n twoN) n := Nat.mod_eq_of_lt small
    (Nat.mod_two_eq_zero_or_one n).elim
      (fun h => Or.inl (hn.trans (congrArg Int.ofNat (low.symm.trans h))))
      (fun h => Or.inr (hn.trans (congrArg Int.ofNat (low.symm.trans h))))

private theorem squareResidueTwo (a : Int) :
    Eq ((a.mul a).emod Int.two) (a.emod Int.two) :=
  (Int.mul_emod a a Int.two).trans
    ((modTwoCases a).elim
      (fun h => (congrArg (fun v : Int => v.emod Int.two) (Eq.map₂ Int.mul h h)).trans
        ((congrArg (fun v : Int => v.emod Int.two) (Int.mul_zero Int.zero)).trans
          ((Int.zero_emod Int.two).trans h.symm)))
      (fun h => (congrArg (fun v : Int => v.emod Int.two) (Eq.map₂ Int.mul h h)).trans
        ((congrArg (fun v : Int => v.emod Int.two) (Int.mul_one Int.one)).trans
          ((Int.natCast_emod Nat.zero.succ twoN).symm.trans
            ((congrArg Int.ofNat (Nat.mod_eq_of_lt Nat.one_lt_two)).trans h.symm)))))

private theorem twiceResidue (a : Int) :
    Eq ((Int.two.mul a).emod fourI)
      ((Int.two.mul (a.emod Int.two)).emod fourI) :=
  let r := a.emod Int.two
  let k := a.ediv Int.two
  let base := Int.two.mul r
  have expand : Eq (Int.two.mul a) (base.add (fourI.mul k)) :=
    (congrArg (Int.two.mul) (Int.emod_add_mul_ediv a Int.two).symm).trans
      ((Int.mul_add Int.two r (Int.two.mul k)).trans
        (congrArg base.add (Int.mul_assoc Int.two Int.two k).symm))
  (congrArg (fun v : Int => v.emod fourI) expand).trans
    (Int.add_mul_emod_self_left base fourI k)

private theorem normParity (q : Quaternion) :
    Eq (Int.ofNat (Nat.mod q.normSq twoN))
      (((q.w.add q.x).add (q.y.add q.z)).emod Int.two) :=
  (Int.natCast_emod q.normSq twoN).trans
    ((congrArg (fun v : Int => v.emod Int.two) (Quaternion.normSq_cast q)).trans
      (addResidue (addResidue (squareResidueTwo q.w) (squareResidueTwo q.x))
        (addResidue (squareResidueTwo q.y) (squareResidueTwo q.z))))

private def parity (x y z r s t : Bool) : Bool :=
  Bool.xor (Bool.xor (Bool.xor x r) (Bool.xor y s)) (Bool.xor z t)

private def residueCoefficient (x y z r s t : Bool) : Int :=
  Bool.rec Int.zero Int.two (parity x y z r s t)

private def residueTest (a expected : Int) : Bool :=
  @decide (Eq (a.emod fourI) (expected.emod fourI))
    (Int.decEq (a.emod fourI) (expected.emod fourI))

private def rowTest (q : Quaternion) (expected : Int) : Bool :=
  Bool.and (residueTest q.w expected) (Bool.and (residueTest q.x expected)
    (Bool.and (residueTest q.y expected) (residueTest q.z expected)))

private def ei : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
private def ej : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
private def ek : Quaternion := ⟨Int.zero, Int.zero, Int.zero, Int.one⟩

private def residueMatrixTest (x y z r s t : Bool) : Bool :=
  let a := doubled x y z
  let b := doubled r s t
  let expected := residueCoefficient x y z r s t
  let test := fun e => rowTest ((a.conj.mul e).mul b) expected
  Bool.and (test Quaternion.one) (Bool.and (test ei) (Bool.and (test ej) (test ek)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem allResidues : Eq (allBits (fun x => allBits (fun y => allBits (fun z =>
      allBits (fun r => allBits (fun s => allBits (residueMatrixTest x y z r s))))))) Bool.true :=
  rfl

private theorem rowDotResidue (q r : Quaternion) (expected : Int)
    (hr : Eq (rowTest r expected) Bool.true) :
    Eq ((q.dot r).emod fourI)
      ((expected.mul ((q.w.add q.x).add (q.y.add q.z))).emod fourI) :=
  let a := expected.emod fourI
  let test := Bool.and_eq_true_iff.mp hr
  let tail := Bool.and_eq_true_iff.mp test.right
  let last := Bool.and_eq_true_iff.mp tail.right
  have h1 : Eq (r.w.emod fourI) a := @of_decide_eq_true _ (Int.decEq (r.w.emod fourI) a) test.left
  have h2 : Eq (r.x.emod fourI) a := @of_decide_eq_true _ (Int.decEq (r.x.emod fourI) a) tail.left
  have h3 : Eq (r.y.emod fourI) a := @of_decide_eq_true _ (Int.decEq (r.y.emod fourI) a) last.left
  have h4 : Eq (r.z.emod fourI) a := @of_decide_eq_true _ (Int.decEq (r.z.emod fourI) a) last.right
  have h := addResidue
    (addResidue (mulResidue (Eq.refl _) h1) (mulResidue (Eq.refl _) h2))
    (addResidue (mulResidue (Eq.refl _) h3) (mulResidue (Eq.refl _) h4))
  have distributive : Eq ((((q.w.mul expected).add (q.x.mul expected))).add
      ((q.y.mul expected).add (q.z.mul expected)))
      (expected.mul ((q.w.add q.x).add (q.y.add q.z))) :=
    (Eq.map₂ Int.add (Int.add_mul q.w q.x expected).symm (Int.add_mul q.y q.z expected).symm).trans
      ((Int.add_mul (q.w.add q.x) (q.y.add q.z) expected).symm.trans
        (Int.mul_comm ((q.w.add q.x).add (q.y.add q.z)) expected))
  h.trans (congrArg (fun v : Int => v.emod fourI) distributive)

private theorem reduceNormResidue (q : Quaternion) (d : Bool) :
    Eq (((Bool.rec (motive := fun _ => Int) Int.zero Int.two d).mul ((q.w.add q.x).add (q.y.add q.z))).emod fourI)
      ((Bool.rec (motive := fun _ => Int) Int.zero Int.two d).mul (Int.ofNat (Nat.mod q.normSq twoN))) :=
  Bool.rec (motive := fun d => Eq (((Bool.rec (motive := fun _ => Int) Int.zero Int.two d).mul ((q.w.add q.x).add (q.y.add q.z))).emod fourI)
      ((Bool.rec (motive := fun _ => Int) Int.zero Int.two d).mul (Int.ofNat (Nat.mod q.normSq twoN))))
    ((congrArg (fun v : Int => v.emod fourI) (Int.zero_mul ((q.w.add q.x).add (q.y.add q.z)))).trans
      ((Int.zero_emod fourI).trans (Int.zero_mul (Int.ofNat (Nat.mod q.normSq twoN))).symm))
    ((twiceResidue ((q.w.add q.x).add (q.y.add q.z))).trans
      ((congrArg (fun v : Int => (Int.two.mul v).emod fourI) (normParity q).symm).trans
        ((Nat.mod_two_eq_zero_or_one q.normSq).elim
          (fun h => Eq.subst (motive := fun v : Nat => Eq ((Int.two.mul (Int.ofNat v)).emod fourI) (Int.two.mul (Int.ofNat v))) h.symm rfl)
          (fun h => Eq.subst (motive := fun v : Nat => Eq ((Int.two.mul (Int.ofNat v)).emod fourI) (Int.two.mul (Int.ofNat v))) h.symm rfl)))) d

/-- The four closed integer numerator coordinates have exactly the same
remainder modulo four, determined by Hamming parity and the input norm parity. -/
public theorem bilateral_numerator_remainder (x y z r s t : Bool) (q : Quaternion) :
    let p := ((doubled x y z).mul q).mul (doubled r s t).conj
    let d := Bool.xor (Bool.xor (Bool.xor x r) (Bool.xor y s)) (Bool.xor z t)
    let expected := (Bool.rec (motive := fun _ => Int) Int.zero Int.two d).mul (Int.ofNat (Nat.mod q.normSq Nat.zero.succ.succ))
    let modFour := Int.ofNat Nat.zero.succ.succ.succ.succ
    And (Eq (p.w.emod modFour) expected) (And (Eq (p.x.emod modFour) expected)
      (And (Eq (p.y.emod modFour) expected) (Eq (p.z.emod modFour) expected))) :=
  let a := doubled x y z
  let b := doubled r s t
  let p := (a.mul q).mul b.conj
  let expected := residueCoefficient x y z r s t
  let all := atBit (atBit (atBit (atBit (atBit (atBit allResidues x) y) z) r) s) t
  let first := Bool.and_eq_true_iff.mp all
  let second := Bool.and_eq_true_iff.mp first.right
  let third := Bool.and_eq_true_iff.mp second.right
  have applyRow (e : Quaternion) (h : Eq (rowTest ((a.conj.mul e).mul b) expected) Bool.true) :=
    (congrArg (fun v : Int => v.emod fourI) (bilateral_row_eval a b q e)).trans
      ((rowDotResidue q ((a.conj.mul e).mul b) expected h).trans (reduceNormResidue q (parity x y z r s t)))
  have dotBasis : ∀ u : Quaternion, And (Eq (u.dot Quaternion.one) u.w)
      (And (Eq (u.dot ei) u.x) (And (Eq (u.dot ej) u.y) (Eq (u.dot ek) u.z))) :=
    fun u =>
      let zero := Int.zero
      let one := Int.one
      let w := u.w
      let x := u.x
      let y := u.y
      let z := u.z
      let first := (Eq.map₂ Int.add (Eq.map₂ Int.add (Int.mul_one w) (Int.mul_zero x))
        (Eq.map₂ Int.add (Int.mul_zero y) (Int.mul_zero z))).trans
        ((Eq.map₂ Int.add (Int.add_zero w) (Int.add_zero zero)).trans (Int.add_zero w))
      let second := (Eq.map₂ Int.add (Eq.map₂ Int.add (Int.mul_zero w) (Int.mul_one x))
        (Eq.map₂ Int.add (Int.mul_zero y) (Int.mul_zero z))).trans
        ((Eq.map₂ Int.add (Int.zero_add x) (Int.add_zero zero)).trans (Int.add_zero x))
      let third := (Eq.map₂ Int.add (Eq.map₂ Int.add (Int.mul_zero w) (Int.mul_zero x))
        (Eq.map₂ Int.add (Int.mul_one y) (Int.mul_zero z))).trans
        ((Eq.map₂ Int.add (Int.add_zero zero) (Int.add_zero y)).trans (Int.zero_add y))
      let fourth := (Eq.map₂ Int.add (Eq.map₂ Int.add (Int.mul_zero w) (Int.mul_zero x))
        (Eq.map₂ Int.add (Int.mul_zero y) (Int.mul_one z))).trans
        ((Eq.map₂ Int.add (Int.add_zero zero) (Int.zero_add z)).trans (Int.zero_add z))
      ⟨first, second, third, fourth⟩
  let h := dotBasis p
  ⟨(congrArg (fun v : Int => v.emod fourI) h.left.symm).trans (applyRow Quaternion.one first.left),
    (congrArg (fun v : Int => v.emod fourI) h.right.left.symm).trans (applyRow ei second.left),
    (congrArg (fun v : Int => v.emod fourI) h.right.right.left.symm).trans (applyRow ej third.left),
    (congrArg (fun v : Int => v.emod fourI) h.right.right.right.symm).trans (applyRow ek third.right)⟩

end D5.S3.Quantum.AURICOmega.NativeBilateralMatrix
