/- GID: D5/S3/Quantum/AURICOmega/IntegralClockGap
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/IntegralClockGap
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Sharp rational separation for the nonzero integral mixed Gram defect. -/

module
prelude
public import OmegaMath.Data.Int
import all OmegaInit.Data.Nat.Basic
import all OmegaInit.Prelude

namespace D5.S3.Quantum.AURICOmega.IntegralClockGap

open Omega

/-- A unit integer increment controls the cross-multiplied ratio. -/
private theorem ratio_gap_one (a b q : Nat) (ha : Nat.le a q) (hab : Nat.lt a b) :
    Nat.le (a.mul q.succ) (b.mul q) :=
  have h := Nat.add_le_add_left ha (a.mul q)
  have hb : Nat.le (a.succ.mul q) (b.mul q) :=
    Nat.mul_le_mul_right q (Nat.succ_le_of_lt hab)
  have first : Eq (a.mul q.succ) ((a.mul q).add a) := Nat.mul_succ a q
  have next : Eq (a.succ.mul q) ((a.mul q).add q) := Nat.succ_mul a q
  Eq.subst (motive := fun n => Nat.le n (b.mul q)) first.symm
    (Nat.le_trans h (Eq.subst (motive := fun n => Nat.le n (b.mul q)) next hb))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
/-- A two-unit increment also controls the ratio at the exceptional bound q+1. -/
private theorem ratio_gap_two (q b : Nat) (hq : Nat.le Nat.one q)
    (hb : Nat.le q.succ.succ.succ b) :
    Nat.le (q.succ.mul q.succ) (b.mul q) :=
  let a := q.succ
  have ha : Nat.le a (q.add q) :=
    Eq.subst (motive := fun x => Nat.le x (q.add q))
      (Nat.add_succ q Nat.zero).symm
      (Nat.add_le_add_left hq q)
  have he : Eq (a.succ.succ.mul q) ((a.mul q).add (q.add q)) :=
    (Nat.succ_mul a.succ q).trans
      ((congrArg (fun x : Nat => x.add q) (Nat.succ_mul a q)).trans
        (Nat.add_assoc (a.mul q) q q))
  have step : Nat.le ((a.mul q).add a) ((a.mul q).add (q.add q)) :=
    Nat.add_le_add_left ha (a.mul q)
  have up : Nat.le (a.succ.succ.mul q) (b.mul q) := Nat.mul_le_mul_right q hb
  Eq.subst (motive := fun n => Nat.le n (b.mul q)) (Nat.mul_succ a q).symm
    (Nat.le_trans step (Eq.subst (motive := fun n => Nat.le n (b.mul q)) he up))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
/-- If a positive clock ratio is built from two distinct integer mixed Gram
products, the multiple-of-N constraint controls even the largest allowed product.
Here N=n+3, q=N(N−2), so q+1=(N−1)^2. -/
private theorem integral_ratio_gap (n p w : Nat)
    (hp : Nat.le p (n.succ.succ.succ.mul n.succ).succ)
    (hne : Not (Eq p (n.succ.succ.succ.mul w))) :
    let N := n.succ.succ.succ
    let q := N.mul n.succ
    let r := N.mul w
    Or (And (Nat.lt p r) (Nat.le (p.mul q.succ) (r.mul q)))
       (And (Nat.lt r p) (Nat.le (r.mul q.succ) (p.mul q))) :=
  let N := n.succ.succ.succ
  let q := N.mul n.succ
  let r := N.mul w
  (Nat.lt_trichotomy p r).elim
    (fun hpr =>
      Or.inl (And.intro hpr
        ((Nat.le_iff_lt_or_eq.mp hp).elim
          (fun h => ratio_gap_one p r q (Nat.succ_le_succ_iff.mp (Nat.succ_le_of_lt h)) hpr)
          (fun he =>
            have hw : Nat.lt n.succ w := Nat.lt_of_not_ge (fun h =>
              have hrq : Nat.le r q := Nat.mul_le_mul_left N h
              have hqp : Nat.lt q p := Eq.subst (motive := fun a => Nat.lt q a) he.symm (Nat.lt_succ_self q)
              Nat.not_lt_of_ge (Nat.le_trans hrq (Nat.le_of_lt hqp)) hpr)
            have hmin : Nat.le (N.mul n.succ.succ) r :=
              Nat.mul_le_mul_left N (Nat.succ_le_of_lt hw)
            have hN : Nat.le Nat.zero.succ.succ.succ N :=
              Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
            have hsum : Nat.le q.succ.succ.succ (q.add N) :=
              Nat.add_le_add_left hN q
            have hup : Nat.le q.succ.succ.succ r :=
              Nat.le_trans hsum (Eq.subst (motive := fun x => Nat.le x r)
                (Nat.mul_succ N n.succ) hmin)
            have hq : Nat.le Nat.one q :=
              Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun e => (Nat.mul_eq_zero.mp e).elim
                (Nat.succ_ne_zero n.succ.succ) (Nat.succ_ne_zero n)))
            Eq.subst (motive := fun a => Nat.le (a.mul q.succ) (r.mul q)) he.symm
              (ratio_gap_two q r hq hup)))))
    (fun h => h.elim (fun e => False.elim (hne e)) (fun hrp =>
      have hrq : Nat.le r q := Nat.succ_le_succ_iff.mp (Nat.le_trans (Nat.succ_le_of_lt hrp) hp)
      Or.inr (And.intro hrp (ratio_gap_one r p q hrq hrp))))

private theorem successor_square (k : Nat) :
    Eq (k.succ.mul k.succ) (k.succ.succ.mul k).succ :=
  (Nat.mul_succ k.succ k).trans
    ((Nat.add_succ (k.succ.mul k) k).trans (congrArg Nat.succ (Nat.succ_mul k.succ k).symm))

/-- The nonzero mixed Gram clock ratio has the sharp gap Q/(Q−1),
expressed by cross multiplication without introducing a logarithm.
Here N=n+3 and Q=(N−1)^2. -/
public theorem mixed_gram_ratio_gap (n u v w : Nat)
    (hu : Nat.le u n.succ.succ) (hv : Nat.le v n.succ.succ)
    (hne : Not (Eq (u.mul v) (n.succ.succ.succ.mul w))) :
    let N := n.succ.succ.succ
    let Q := n.succ.succ.mul n.succ.succ
    let q := N.mul n.succ
    let p := u.mul v
    let r := N.mul w
    Or (And (Nat.lt p r) (Nat.le (p.mul Q) (r.mul q)))
       (And (Nat.lt r p) (Nat.le (r.mul Q) (p.mul q))) :=
  let N := n.succ.succ.succ
  let q := N.mul n.succ
  let p := u.mul v
  let r := N.mul w
  let Q := n.succ.succ.mul n.succ.succ
  have hQ : Eq Q q.succ := successor_square n.succ
  have hp : Nat.le p q.succ := Eq.subst (motive := Nat.le p) hQ (Nat.mul_le_mul hu hv)
  Eq.subst (motive := fun t =>
    Or (And (Nat.lt p r) (Nat.le (p.mul t) (r.mul q)))
       (And (Nat.lt r p) (Nat.le (r.mul t) (p.mul q)))) hQ.symm
    (integral_ratio_gap n p w hp hne)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
public theorem mixed_gram_ratio_gap_eq_iff (n u v w : Nat)
    (hu : Nat.le u n.succ.succ) (hv : Nat.le v n.succ.succ) :
    let N := n.succ.succ.succ
    let Q := n.succ.succ.mul n.succ.succ
    let q := N.mul n.succ
    let p := u.mul v
    let r := N.mul w
    Iff
      (Or (And (Nat.lt p r) (Eq (p.mul Q) (r.mul q)))
          (And (Nat.lt r p) (Eq (r.mul Q) (p.mul q))))
      (And (Eq p Q) (Eq r q)) :=
  let N := n.succ.succ.succ
  let q := N.mul n.succ
  let p := u.mul v
  let r := N.mul w
  let Q := n.succ.succ.mul n.succ.succ
  have hQ : Eq Q q.succ := successor_square n.succ
  have hp : Nat.le p q.succ := Eq.subst (motive := Nat.le p) hQ (Nat.mul_le_mul hu hv)
  have increment_bound : ∀ (a b t : Nat), Nat.le (a.add t) b →
      Eq (a.mul q.succ) (b.mul q) → Nat.le (t.mul q) a :=
    fun a b t hstep he =>
      have hmul : Nat.le ((a.add t).mul q) (b.mul q) := Nat.mul_le_mul_right q hstep
      have hsum : Nat.le ((a.mul q).add (t.mul q)) ((a.mul q).add a) :=
        Eq.subst (motive := fun x => Nat.le ((a.mul q).add (t.mul q)) x)
          (he.symm.trans (Nat.mul_succ a q))
          (Eq.subst (motive := fun x => Nat.le x (b.mul q)) (Nat.add_mul a t q) hmul)
      Nat.le_of_add_le_add_left hsum
  have unit_bound : ∀ (a b : Nat), Nat.lt a b →
      Eq (a.mul q.succ) (b.mul q) → Nat.le q a :=
    fun a b hab he =>
      Eq.subst (motive := fun x => Nat.le x a) (Nat.one_mul q)
        (increment_bound a b Nat.one (Nat.succ_le_of_lt hab) he)
  have claim :
      Iff (Or (And (Nat.lt p r) (Eq (p.mul q.succ) (r.mul q)))
              (And (Nat.lt r p) (Eq (r.mul q.succ) (p.mul q))))
          (And (Eq p q.succ) (Eq r q)) :=
    Iff.intro
      (fun h => h.elim
        (fun he =>
          have hqr : Nat.lt q r := Nat.lt_of_le_of_lt (unit_bound p r he.1 he.2) he.1
          have hw : Nat.lt n.succ w := Nat.lt_of_not_ge (fun h =>
            Nat.not_lt_of_ge (Nat.mul_le_mul_left N h) hqr)
          have hN : Nat.le Nat.zero.succ.succ.succ N :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
          have hr : Nat.le q.succ.succ.succ r :=
            Nat.le_trans (Nat.add_le_add_left hN q)
              (Eq.subst (motive := fun x => Nat.le x r) (Nat.mul_succ N n.succ)
                (Nat.mul_le_mul_left N (Nat.succ_le_of_lt hw)))
          have hstep : Nat.le (p.add Nat.zero.succ.succ) r :=
            Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ hp)) hr
          have htwice : Nat.le (q.add q) p :=
            Eq.subst (motive := fun x => Nat.le x p) (Nat.two_mul q)
              (increment_bound p r Nat.zero.succ.succ hstep he.2)
          have hqone : Nat.le q Nat.one :=
            Nat.le_of_add_le_add_left
              (Eq.subst (motive := Nat.le (q.add q)) (Nat.add_succ q Nat.zero).symm
                (Nat.le_trans htwice hp))
          have hk : Nat.le Nat.one n.succ := Nat.succ_le_succ (Nat.zero_le n)
          have hNq : Nat.le N q :=
            Eq.subst (motive := fun x => Nat.le x q) (Nat.mul_one N)
              (Nat.mul_le_mul_left N hk)
          have h1N : Nat.lt Nat.one N :=
            Nat.lt_of_succ_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n.succ)))
          False.elim (Nat.not_lt_of_ge hqone (Nat.lt_of_lt_of_le h1N hNq)))
        (fun he =>
          have hrq : Nat.le r q :=
            Nat.succ_le_succ_iff.mp (Nat.le_trans (Nat.succ_le_of_lt he.1) hp)
          have er : Eq r q := Nat.le_antisymm hrq (unit_bound r p he.1 he.2)
          have hlt : Nat.lt q p :=
            Eq.subst (motive := fun x => Nat.lt x p) er he.1
          have hqp : Nat.le q.succ p := Nat.succ_le_of_lt hlt
          And.intro (Nat.le_antisymm hp hqp) er))
      (fun h =>
        have hrp : Nat.lt r p :=
          Eq.subst (motive := fun x => Nat.lt x p) h.2.symm
            (Eq.subst (motive := Nat.lt q) h.1.symm (Nat.lt_succ_self q))
        have he : Eq (r.mul q.succ) (p.mul q) :=
          Eq.subst (motive := fun x => Eq (x.mul q.succ) (p.mul q)) h.2.symm
            (Eq.subst (motive := fun x => Eq (q.mul q.succ) (x.mul q)) h.1.symm
              (Nat.mul_comm q q.succ))
        Or.inr (And.intro hrp he))
  Eq.subst (motive := fun t =>
    Iff (Or (And (Nat.lt p r) (Eq (p.mul t) (r.mul q)))
            (And (Nat.lt r p) (Eq (r.mul t) (p.mul q))))
        (And (Eq p t) (Eq r q))) hQ.symm claim

/-- The sharp equality condition also identifies each of the three overlaps. -/
public theorem mixed_gram_ratio_gap_eq_iff_overlaps (n u v w : Nat)
    (hu : Nat.le u n.succ.succ) (hv : Nat.le v n.succ.succ) :
    let N := n.succ.succ.succ
    let Q := n.succ.succ.mul n.succ.succ
    let q := N.mul n.succ
    let p := u.mul v
    let r := N.mul w
    Iff
      (Or (And (Nat.lt p r) (Eq (p.mul Q) (r.mul q)))
          (And (Nat.lt r p) (Eq (r.mul Q) (p.mul q))))
      (And (Eq u n.succ.succ) (And (Eq v n.succ.succ) (Eq w n.succ))) :=
  let N := n.succ.succ.succ
  let k := n.succ.succ
  have hk : Nat.lt Nat.zero k := Nat.succ_le_succ (Nat.zero_le n.succ)
  have hN : Nat.lt Nat.zero N := Nat.succ_le_succ (Nat.zero_le n.succ.succ)
  have products := mixed_gram_ratio_gap_eq_iff n u v w hu hv
  Iff.intro
    (fun h =>
      have e := products.mp h
      have eu : Eq u k := (Nat.le_iff_lt_or_eq.mp hu).elim
        (fun a =>
          have below := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left u hv)
            (Nat.mul_lt_mul_of_pos_right a hk)
          False.elim (Nat.lt_irrefl (k.mul k) (Eq.subst (motive := fun z => Nat.lt z (k.mul k)) e.1 below)))
        (fun a => a)
      have ev : Eq v k := (Nat.le_iff_lt_or_eq.mp hv).elim
        (fun a =>
          have below := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right v hu)
            (Nat.mul_lt_mul_of_pos_left a hk)
          False.elim (Nat.lt_irrefl (k.mul k) (Eq.subst (motive := fun z => Nat.lt z (k.mul k)) e.1 below)))
        (fun a => a)
      have ew : Eq w n.succ := Nat.eq_of_mul_eq_mul_left hN e.2
      And.intro eu (And.intro ev ew))
    (fun h => products.mpr (And.intro (Eq.map₂ Nat.mul h.1 h.2.1) (congrArg N.mul h.2.2)))

end D5.S3.Quantum.AURICOmega.IntegralClockGap
