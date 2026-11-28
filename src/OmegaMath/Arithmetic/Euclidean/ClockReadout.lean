module
prelude
public import OmegaMath.Arithmetic.Euclidean.Division

/-! Omega original.

Divisibility characterizes exact recovery of a synchronized modular clock.
-/

noncomputable section

namespace Omega.Arithmetic

open Omega

private abbrev phase (period tick : Nat) : Nat := (divMod tick period).remainder

private theorem phase_of_phase {m d : Nat} (hm : Nat.lt Nat.zero m)
    (hd : Nat.lt Nat.zero d) (h : Dvd d m) (tick : Nat) :
    Eq (phase d (phase m tick)) (phase d tick) :=
  h.elim (fun k hk =>
    let mq := divMod tick m
    let dq := divMod mq.remainder d
    have mSpec := divMod_spec tick m hm
    have dSpec := divMod_spec mq.remainder d hd
    have directSpec := divMod_spec tick d hd
    have product : Eq (m.mul mq.quotient) (d.mul (k.mul mq.quotient)) :=
      (congrArg (fun p : Nat => p.mul mq.quotient) hk).trans (Nat.mul_assoc d k mq.quotient)
    have addProduct := congrArg (fun n : Nat => n.add mq.remainder) product
    have addRemainder := congrArg (Nat.add (d.mul (k.mul mq.quotient))) dSpec.left
    have split : Eq tick ((d.mul ((k.mul mq.quotient).add dq.quotient)).add dq.remainder) :=
      mSpec.left.trans (
        (addProduct.trans addRemainder).trans (
          (Nat.add_assoc _ _ _).symm.trans (
            congrArg (fun n : Nat => n.add dq.remainder)
              (Nat.mul_add d (k.mul mq.quotient) dq.quotient).symm)))
    divMod_remainder_unique (split.symm.trans directSpec.left) dSpec.right directSpec.right)

/-- A zero-aligned period can be recovered from the observing clock precisely when it divides that clock's period. -/
public theorem phaseDecoder_iff_dvd {m d : Nat}
    (hm : Nat.lt Nat.zero m) (hd : Nat.lt Nat.zero d) :
    Iff (Exists (fun f : Nat → Nat =>
      ∀ t, Eq (f (divMod t m).remainder) (divMod t d).remainder)) (Dvd d m) :=
  Iff.intro
    (fun hf => hf.elim (fun f decode =>
      have mAtZero := (dvd_iff_remainder_zero Nat.zero m hm).mp (dvd_zero m)
      have mAtPeriod := (dvd_iff_remainder_zero m m hm).mp (dvd_refl m)
      have dAtZero := (dvd_iff_remainder_zero Nat.zero d hd).mp (dvd_zero d)
      have equalObservations := mAtPeriod.trans mAtZero.symm
      have dAtPeriod := (decode m).symm.trans
        ((congrArg f equalObservations).trans ((decode Nat.zero).trans dAtZero))
      (dvd_iff_remainder_zero m d hd).mpr dAtPeriod))
    (fun h => Exists.intro (phase d) (phase_of_phase hm hd h))

/-- Even testing for reset is enough to imply recoverability of the entire hidden phase. -/
public theorem phaseResetTest_iff_dvd {m d : Nat}
    (hm : Nat.lt Nat.zero m) (hd : Nat.lt Nat.zero d) :
    Iff (Exists (fun accept : Nat → Prop =>
      ∀ t, Iff (accept (divMod t m).remainder) (Eq (divMod t d).remainder Nat.zero))) (Dvd d m) :=
  Iff.intro
    (fun ht => ht.elim (fun accept test =>
      have mAtZero := (dvd_iff_remainder_zero Nat.zero m hm).mp (dvd_zero m)
      have mAtPeriod := (dvd_iff_remainder_zero m m hm).mp (dvd_refl m)
      have dAtZero := (dvd_iff_remainder_zero Nat.zero d hd).mp (dvd_zero d)
      have atZero := (test Nat.zero).mpr dAtZero
      have atPeriod := Eq.subst (motive := accept) (mAtZero.trans mAtPeriod.symm) atZero
      (dvd_iff_remainder_zero m d hd).mpr ((test m).mp atPeriod)))
    (fun h =>
      Exists.intro (fun x => Eq (phase d x) Nat.zero) (fun t =>
        have e := phase_of_phase hm hd h t
        Iff.intro (fun hz => e.symm.trans hz) (fun hz => e.trans hz)))

end Omega.Arithmetic
