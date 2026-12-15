/- GID: D5/S3/Arith/Robin/CappedEulerProduct
   generality: G
   mirror-B: D5/B/S3/Arith/Robin/CappedEulerProduct
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact integer mass and tail certificates for arbitrary-rank capped Euler exponent boxes. -/

module
prelude
public import OmegaMath.Algebra.BigOperators.Range
public import OmegaMath.Arithmetic.Euclidean.Division
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Data.Nat.MinMax
import all OmegaInit.Prelude

noncomputable section
@[expose] public section

namespace D5.S3.Arith.Robin.CappedEulerProduct

open Omega Omega.Arithmetic

/-- The weight at reverse exponent index j, with base p=q+1. Index zero
represents the capped tail atom and the other indices the exact exponents. -/
def cappedWeight (q j : Nat) : Nat :=
  Nat.rec Nat.one (fun k _ => q.mul (q.succ.pow k)) j

/-- Sum the reverse-index weights from zero through m (inclusive). -/
def cappedRowMass (q m : Nat) : Nat :=
  sumRange Nat.zero Nat.add (cappedWeight q) m.succ

/-- Every capped row has mass (q+1)^m. This normalizes the whole row
without using an infinite geometric series. -/
theorem capped_row_mass (q m : Nat) :
    Eq (cappedRowMass q m) (q.succ.pow m) :=
  Nat.rec (motive := fun m => Eq (cappedRowMass q m) (q.succ.pow m))
    (Nat.zero_add Nat.one)
    (fun k ih =>
      let a := q.succ.pow k
      (congrArg (fun x => x.add (q.mul a)) ih).trans
        ((Nat.add_comm a (q.mul a)).trans
          ((congrArg (fun x => x.add a) (Nat.mul_comm q a)).trans
            ((Nat.mul_succ a q).symm.trans (Nat.pow_succ q.succ k).symm)))) m

/-- If the cap is m+h, the event that the exponent is at least h has
unnormalized mass given by the row through m. Its normalized mass is p^(-h),
expressed by this exact integer cross multiplication. -/
theorem capped_row_tail (q m h : Nat) :
    Eq ((cappedRowMass q m).mul (q.succ.pow h)) (cappedRowMass q (m.add h)) :=
  (congrArg (fun x => x.mul (q.succ.pow h)) (capped_row_mass q m)).trans
    ((Nat.pow_add q.succ m h).symm.trans (capped_row_mass q (m.add h)).symm)

private theorem sumRange_nat_mul_right (f : Nat → Nat) (a n : Nat) :
    Eq (sumRange Nat.zero Nat.add (fun j => (f j).mul a) n)
      ((sumRange Nat.zero Nat.add f n).mul a) :=
  Nat.rec (motive := fun n => Eq (sumRange Nat.zero Nat.add (fun j => (f j).mul a) n)
    ((sumRange Nat.zero Nat.add f n).mul a))
    (Nat.zero_mul a).symm
    (fun k ih => (congrArg (fun x => x.add ((f k).mul a)) ih).trans
      (Nat.add_mul (sumRange Nat.zero Nat.add f k) (f k) a).symm) n

/-- An arbitrary finite exponent box, enumerated by nested integer sums.
The list stores p−1 for each base p, and caps can vary by base. -/
def cappedBoxMass (cap : Nat → Nat) (qs : NatList) : Nat :=
  NatList.rec Nat.one (fun q _ tail =>
    sumRange Nat.zero Nat.add (fun j => (cappedWeight q j).mul tail) (cap q).succ) qs

/-- Product of the exact marginal normalizers. -/
def cappedBoxPower (cap : Nat → Nat) (qs : NatList) : Nat :=
  NatList.rec Nat.one (fun q _ tail => (q.succ.pow (cap q)).mul tail) qs

/-- The complete capped exponent box has exactly the product mass; this holds
at arbitrary list length, before the distinct-prime divisor interpretation. -/
theorem capped_box_mass (cap : Nat → Nat) (qs : NatList) :
    Eq (cappedBoxMass cap qs) (cappedBoxPower cap qs) :=
  NatList.rec (motive := fun qs => Eq (cappedBoxMass cap qs) (cappedBoxPower cap qs))
    rfl
    (fun q tail ih =>
      (sumRange_nat_mul_right (cappedWeight q) (cappedBoxMass cap tail) (cap q).succ).trans
        ((congrArg (fun x => x.mul (cappedBoxMass cap tail)) (capped_row_mass q (cap q))).trans
          (congrArg (q.succ.pow (cap q)).mul ih))) qs

/-- At every head base the exact tail normalization remains valid jointly
with an arbitrary independent finite tail box. -/
theorem capped_box_head_tail (q m h : Nat) (cap : Nat → Nat) (qs : NatList) :
    Eq ((sumRange Nat.zero Nat.add
      (fun j => (cappedWeight q j).mul (cappedBoxMass cap qs)) m.succ).mul (q.succ.pow h))
      (sumRange Nat.zero Nat.add
        (fun j => (cappedWeight q j).mul (cappedBoxMass cap qs)) (m.add h).succ) :=
  let t := cappedBoxMass cap qs
  let p := q.succ.pow h
  (congrArg (fun x => x.mul p) (sumRange_nat_mul_right (cappedWeight q) t m.succ)).trans
    ((Nat.mul_assoc (cappedRowMass q m) t p).trans
      ((congrArg (cappedRowMass q m).mul (Nat.mul_comm t p)).trans
        ((Nat.mul_assoc (cappedRowMass q m) p t).symm.trans
          ((congrArg (fun x => x.mul t) (capped_row_tail q m h)).trans
            (sumRange_nat_mul_right (cappedWeight q) t (m.add h).succ).symm))))

/-- The integer indicator of an integer cost exceeding a cutoff. -/
def exceeds (cost : Nat) : Nat → Nat :=
  Nat.rec (fun _ => Nat.zero)
    (fun w prev k => Nat.rec Nat.one (fun j _ => prev j) k) cost

private theorem sumRange_zero (n : Nat) :
    Eq (sumRange Nat.zero Nat.add (fun _ => Nat.zero) n) Nat.zero :=
  Nat.rec (motive := fun n => Eq (sumRange Nat.zero Nat.add (fun _ => Nat.zero) n) Nat.zero)
    rfl (fun k ih => (congrArg (fun x => x.add Nat.zero) ih).trans (Nat.add_zero Nat.zero)) n

private theorem sumRange_shift (f : Nat → Nat) (n : Nat) :
    Eq (sumRange Nat.zero Nat.add f n.succ)
      ((f Nat.zero).add (sumRange Nat.zero Nat.add (fun j => f j.succ) n)) :=
  Nat.rec (motive := fun n => Eq (sumRange Nat.zero Nat.add f n.succ)
      ((f Nat.zero).add (sumRange Nat.zero Nat.add (fun j => f j.succ) n)))
    ((Nat.zero_add (f Nat.zero)).trans (Nat.add_zero (f Nat.zero)).symm)
    (fun k ih => (congrArg (fun x => x.add (f k.succ)) ih).trans
      (Nat.add_assoc (f Nat.zero) (sumRange Nat.zero Nat.add (fun j => f j.succ) k) (f k.succ))) n

private theorem min_succ (w m : Nat) : Eq (Nat.min w.succ m.succ) (Nat.min w m).succ :=
  (Nat.le_total w m).elim
    (fun h => (Nat.min_eq_left (Nat.succ_le_succ h)).trans
      (congrArg Nat.succ (Nat.min_eq_left h)).symm)
    (fun h => (Nat.min_eq_right (Nat.succ_le_succ h)).trans
      (congrArg Nat.succ (Nat.min_eq_right h)).symm)

private theorem one_add_succ (n : Nat) : Eq (Nat.one.add n) n.succ :=
  (Nat.add_comm Nat.one n).trans
    ((Nat.add_succ n Nat.zero).trans (congrArg Nat.succ (Nat.add_zero n)))

/-- Exact finite count of the discarded cutoffs below a cap. -/
theorem survival_count_eq_min (w m : Nat) :
    Eq (sumRange Nat.zero Nat.add (exceeds w) m) (Nat.min w m) :=
  Nat.rec (motive := fun w => ∀ m, Eq (sumRange Nat.zero Nat.add (exceeds w) m) (Nat.min w m))
    (fun m => (sumRange_zero m).trans (Nat.min_eq_left (Nat.zero_le m)).symm)
    (fun w ih m => Nat.rec (motive := fun m => Eq (sumRange Nat.zero Nat.add (exceeds w.succ) m)
      (Nat.min w.succ m))
      (Nat.min_eq_right (Nat.zero_le w.succ)).symm
      (fun k _ => (sumRange_shift (exceeds w.succ) k).trans
        ((congrArg Nat.one.add (ih k)).trans
          ((one_add_succ (Nat.min w k)).trans (min_succ w k).symm))) m) w m

private theorem sumRange_nat_add (f g : Nat → Nat) (n : Nat) :
    Eq (sumRange Nat.zero Nat.add (fun i => (f i).add (g i)) n)
      ((sumRange Nat.zero Nat.add f n).add (sumRange Nat.zero Nat.add g n)) :=
  Nat.rec (motive := fun n => Eq (sumRange Nat.zero Nat.add (fun i => (f i).add (g i)) n)
      ((sumRange Nat.zero Nat.add f n).add (sumRange Nat.zero Nat.add g n)))
    (Nat.add_zero Nat.zero).symm
    (fun k ih =>
      let a := sumRange Nat.zero Nat.add f k
      let b := sumRange Nat.zero Nat.add g k
      let c := f k
      let d := g k
      (congrArg (fun x => x.add (c.add d)) ih).trans
        ((Nat.add_assoc a b (c.add d)).trans
          ((congrArg a.add ((Nat.add_assoc b c d).symm.trans
            ((congrArg (fun x => x.add d) (Nat.add_comm b c)).trans (Nat.add_assoc c b d)))).trans
            (Nat.add_assoc a c (b.add d)).symm))) n

private theorem sumRange_nat_swap (f : Nat → Nat → Nat) (n m : Nat) :
    Eq (sumRange Nat.zero Nat.add (fun x => sumRange Nat.zero Nat.add (f x) m) n)
      (sumRange Nat.zero Nat.add (fun y => sumRange Nat.zero Nat.add (fun x => f x y) n) m) :=
  Nat.rec (motive := fun n =>
    Eq (sumRange Nat.zero Nat.add (fun x => sumRange Nat.zero Nat.add (f x) m) n)
      (sumRange Nat.zero Nat.add (fun y => sumRange Nat.zero Nat.add (fun x => f x y) n) m))
    (sumRange_zero m).symm
    (fun k ih => (congrArg (fun a => a.add (sumRange Nat.zero Nat.add (f k) m)) ih).trans
      (sumRange_nat_add (fun y => sumRange Nat.zero Nat.add (fun x => f x y) k) (f k) m).symm) n

private theorem sumRange_nat_congr (f g : Nat → Nat) (h : ∀ x, Eq (f x) (g x)) (n : Nat) :
    Eq (sumRange Nat.zero Nat.add f n) (sumRange Nat.zero Nat.add g n) :=
  Nat.rec (motive := fun n => Eq (sumRange Nat.zero Nat.add f n) (sumRange Nat.zero Nat.add g n))
    rfl (fun k ih => (congrArg (fun x => x.add (f k)) ih).trans
      (congrArg (sumRange Nat.zero Nat.add g k).add (h k))) n

/-- The discarded mass at cutoff k of an arbitrary finite weighted cost list. -/
def weightedTailMass (n : Nat) (cost weight : Nat → Nat) (k : Nat) : Nat :=
  sumRange Nat.zero Nat.add (fun i => (exceeds (cost i) k).mul (weight i)) n

/-- The exact finite layer-cake deficit identity, with arbitrary weighted
integer costs. Summing discarded mass at all cutoffs below m equals the
weighted minimum of each cost and the cap. -/
theorem capped_deficit_identity (n m : Nat) (cost weight : Nat → Nat) :
    Eq (sumRange Nat.zero Nat.add (weightedTailMass n cost weight) m)
      (sumRange Nat.zero Nat.add (fun i => (Nat.min (cost i) m).mul (weight i)) n) :=
  (sumRange_nat_swap (fun k i => (exceeds (cost i) k).mul (weight i)) m n).trans
    (sumRange_nat_congr _ _ (fun i =>
      (sumRange_nat_mul_right (exceeds (cost i)) (weight i) m).trans
        (congrArg (fun x => x.mul (weight i)) (survival_count_eq_min (cost i) m))) n)

end D5.S3.Arith.Robin.CappedEulerProduct
