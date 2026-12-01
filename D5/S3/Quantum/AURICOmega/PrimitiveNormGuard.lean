/- GID: D5/S3/Quantum/AURICOmega/PrimitiveNormGuard
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/PrimitiveNormGuard
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact natural primitive norm quotient criterion for a literal rational tangent scale. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
public import OmegaMath.Arithmetic.Euclidean.GCD
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.PrimitiveNormGuard

open Omega Omega.Arithmetic

/-- If b,a are coprime, a literal square-norm quotient has integral scale
exactly when its primitive norm divides the invariant norm. -/
public theorem norm_divides_iff_reduced_denominator_one (N M a b : Nat)
    (hm : Not (Eq M Nat.zero))
    (hg : Eq (gcd b a) Nat.one)
    (h : Eq (N.mul (b.mul b)) (M.mul (a.mul a))) :
    Iff (Dvd M N) (Eq b Nat.one) :=
  Iff.intro
    (fun hn => hn.elim (fun k hk =>
      have scaled : Eq (M.mul (k.mul (b.mul b))) (M.mul (a.mul a)) :=
        ((Nat.mul_assoc M k (b.mul b)).symm.trans
          ((congrArg (fun x : Nat => x.mul (b.mul b)) hk).symm.trans h))
      have cancelled := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) scaled
      have hdiv : Dvd b (a.mul a) :=
        Exists.intro (b.mul k)
          (cancelled.symm.trans
            ((Nat.mul_comm k (b.mul b)).trans (Nat.mul_assoc b b k)))
      have hba : Dvd b a := dvd_of_dvd_mul_of_gcd_eq_one hg hdiv
      dvd_one (Eq.subst (motive := Dvd b) hg (dvd_gcd (dvd_refl b) hba))))
    (fun hb =>
      have hb2 : Eq (b.mul b) Nat.one :=
        (Eq.map₂ Nat.mul hb hb).trans (Nat.mul_one Nat.one)
      Exists.intro (a.mul a)
        ((Nat.mul_one N).symm.trans ((congrArg N.mul hb2).symm.trans h)))

/-- The exact literal-scale guard given a primitive signed Bezout vector.
The natural norm equality is supplied by the rational similarity/isometry. -/
public theorem literal_scale_iff_primitive_norm_divides (N a b : Nat) (r v : Quaternion)
    (hr : r.Nonzero) (hbez : Eq (r.dot v) Int.one)
    (hg : Eq (gcd b a) Nat.one)
    (h : Eq (N.mul (b.mul b)) (r.normSq.mul (a.mul a))) :
    Iff (Exists (fun q : Quaternion =>
      Eq (Quaternion.scale (Int.ofNat b) q) (Quaternion.scale (Int.ofNat a) r)))
      (Dvd r.normSq N) :=
  let criterion := norm_divides_iff_reduced_denominator_one N r.normSq a b
    (Quaternion.normSq_ne_zero hr) hg h
  Iff.intro
    (fun e => e.elim (fun q eq =>
      have scalar : Eq ((Int.ofNat b).mul (q.dot v)) (Int.ofNat a) :=
        (Quaternion.dot_scale (Int.ofNat b) q v).symm.trans
          ((congrArg (fun x : Quaternion => x.dot v) eq).trans
            ((Quaternion.dot_scale (Int.ofNat a) r v).trans
              ((congrArg (Int.ofNat a).mul hbez).trans (Int.mul_one (Int.ofNat a)))))
      have hba : Dvd b a := Exists.intro (q.dot v).natAbs
        ((congrArg Int.natAbs scalar.symm).trans (Int.natAbs_mul (Int.ofNat b) (q.dot v)))
      criterion.mpr (dvd_one (Eq.subst (motive := Dvd b) hg (dvd_gcd (dvd_refl b) hba)))))
    (fun hd =>
      let q := Quaternion.scale (Int.ofNat a) r
      Exists.intro q ((congrArg (fun k : Nat => Quaternion.scale (Int.ofNat k) q)
        (criterion.mp hd)).trans (Quaternion.scale_one q)))

/-- Remove two relatively prime factors from a divisor relation. -/
private theorem remove_coprime_square (x a b : Nat)
    (hg : Eq (gcd b a) Nat.one) (h : Dvd b (x.mul (a.mul a))) : Dvd b x :=
  have ordered : Dvd b (a.mul (a.mul x)) :=
    Eq.subst (motive := Dvd b) ((Nat.mul_comm x (a.mul a)).trans (Nat.mul_assoc a a x)) h
  dvd_of_dvd_mul_of_gcd_eq_one hg (dvd_of_dvd_mul_of_gcd_eq_one hg ordered)

/-- A common divisor of b and the square of a is one when b,a are coprime. -/
private theorem common_divisor_square_right (b a d : Nat)
    (hg : Eq (gcd b a) Nat.one) (hdb : Dvd d b) (hda : Dvd d (a.mul a)) :
    Eq d Nat.one :=
  have rel : Eq (gcd d a) Nat.one :=
    dvd_one (Eq.subst (motive := Dvd (gcd d a)) hg
      (dvd_gcd (dvd_trans (gcd_dvd_left d a) hdb) (gcd_dvd_right d a)))
  have da : Dvd d a := dvd_of_dvd_mul_of_gcd_eq_one rel hda
  dvd_one (Eq.subst (motive := Dvd d) hg (dvd_gcd hdb da))

/-- Coprime natural numbers have no nontrivial common divisor of their squares. -/
private theorem common_divisor_squares (b a d : Nat)
    (hg : Eq (gcd b a) Nat.one) (hdb : Dvd d (b.mul b))
    (hda : Dvd d (a.mul a)) : Eq d Nat.one :=
  have rel : Eq (gcd d b) Nat.one :=
    common_divisor_square_right b a (gcd d b) hg (gcd_dvd_right d b)
      (dvd_trans (gcd_dvd_left d b) hda)
  common_divisor_square_right b a d hg (dvd_of_dvd_mul_of_gcd_eq_one rel hdb) hda

/-- A reduced literal square quotient factors through a common integral norm. -/
private theorem square_quotient_factors (N M a b : Nat)
    (hb : Nat.lt Nat.zero b) (hg : Eq (gcd b a) Nat.one)
    (h : Eq (N.mul (b.mul b)) (M.mul (a.mul a))) :
    Exists (fun k : Nat => And (Eq M (k.mul (b.mul b))) (Eq N (k.mul (a.mul a)))) :=
  have db : Dvd b (M.mul (a.mul a)) :=
    Exists.intro (b.mul N) (h.symm.trans
      ((Nat.mul_comm N (b.mul b)).trans (Nat.mul_assoc b b N)))
  (remove_coprime_square M a b hg db).elim (fun m hm =>
    have scaled : Eq (b.mul (N.mul b)) (b.mul (m.mul (a.mul a))) :=
      (Nat.mul_left_comm b N b).trans (h.trans
        ((congrArg (fun z : Nat => z.mul (a.mul a)) hm).trans (Nat.mul_assoc b m (a.mul a))))
    have cancelled := Nat.eq_of_mul_eq_mul_left hb scaled
    have dbm : Dvd b (m.mul (a.mul a)) :=
      Exists.intro N (cancelled.symm.trans (Nat.mul_comm N b))
    (remove_coprime_square m a b hg dbm).elim (fun k hmk =>
      have mf : Eq M (k.mul (b.mul b)) := hm.trans
        ((congrArg b.mul hmk).trans
          ((Nat.mul_assoc b b k).symm.trans (Nat.mul_comm (b.mul b) k)))
      have nf : Eq N (k.mul (a.mul a)) := Nat.eq_of_mul_eq_mul_left hb
        ((Nat.mul_comm b N).trans (cancelled.trans
          ((congrArg (fun z : Nat => z.mul (a.mul a)) hmk).trans (Nat.mul_assoc b k (a.mul a)))))
      Exists.intro k (And.intro mf nf)))

/-- The denominator squared equals the primitive norm divided by the gcd
of the primitive and invariant norms, expressed without division. -/
public theorem reduced_denominator_square_gcd (N M a b : Nat)
    (hb : Nat.lt Nat.zero b) (hm : Not (Eq M Nat.zero))
    (hg : Eq (gcd b a) Nat.one)
    (h : Eq (N.mul (b.mul b)) (M.mul (a.mul a))) :
    Eq ((gcd M N).mul (b.mul b)) M :=
  (square_quotient_factors N M a b hb hg h).elim (fun k factors =>
    have hk : Nat.lt Nat.zero k := Nat.pos_of_ne_zero (fun e => hm
      (factors.1.trans ((congrArg (fun z : Nat => z.mul (b.mul b)) e).trans (Nat.zero_mul (b.mul b)))))
    have dk : Dvd k (gcd M N) :=
      dvd_gcd (Exists.intro (b.mul b) factors.1) (Exists.intro (a.mul a) factors.2)
    dk.elim (fun d hd =>
      have db : Dvd d (b.mul b) := (gcd_dvd_left M N).elim (fun z hz =>
        Exists.intro z (Nat.eq_of_mul_eq_mul_left hk (factors.1.symm.trans
          (hz.trans ((congrArg (fun x : Nat => x.mul z) hd).trans (Nat.mul_assoc k d z))))))
      have da : Dvd d (a.mul a) := (gcd_dvd_right M N).elim (fun z hz =>
        Exists.intro z (Nat.eq_of_mul_eq_mul_left hk (factors.2.symm.trans
          (hz.trans ((congrArg (fun x : Nat => x.mul z) hd).trans (Nat.mul_assoc k d z))))))
      have gd : Eq (gcd M N) k := hd.trans
        ((congrArg k.mul (common_divisor_squares b a d hg db da)).trans (Nat.mul_one k))
      (congrArg (fun x : Nat => x.mul (b.mul b)) gd).trans factors.1.symm))

/-- Arbitrary input scaling clears a reduced primitive quaternion exactly
when its denominator divides that scale. -/
public theorem clears_reduced_scale_iff_dvd (a b s : Nat) (r v : Quaternion)
    (hbez : Eq (r.dot v) Int.one) (hg : Eq (gcd b a) Nat.one) :
    Iff (Exists (fun q : Quaternion =>
      Eq (Quaternion.scale (Int.ofNat b) q)
        (Quaternion.scale (Int.ofNat (a.mul s)) r))) (Dvd b s) :=
  Iff.intro
    (fun e => e.elim (fun q eq =>
      have scalar : Eq ((Int.ofNat b).mul (q.dot v)) (Int.ofNat (a.mul s)) :=
        (Quaternion.dot_scale (Int.ofNat b) q v).symm.trans
          ((congrArg (fun x : Quaternion => x.dot v) eq).trans
            ((Quaternion.dot_scale (Int.ofNat (a.mul s)) r v).trans
              ((congrArg (Int.ofNat (a.mul s)).mul hbez).trans
                (Int.mul_one (Int.ofNat (a.mul s))))))
      have divides : Dvd b (a.mul s) := Exists.intro (q.dot v).natAbs
        ((congrArg Int.natAbs scalar.symm).trans (Int.natAbs_mul (Int.ofNat b) (q.dot v)))
      dvd_of_dvd_mul_of_gcd_eq_one hg divides))
    (fun hd => hd.elim (fun k hk =>
      have scaled : Eq (b.mul (k.mul a)) (a.mul s) :=
        (Nat.mul_assoc b k a).symm.trans
          ((congrArg (fun n : Nat => n.mul a) hk.symm).trans (Nat.mul_comm s a))
      have cast : Eq ((Int.ofNat b).mul (Int.ofNat (k.mul a))) (Int.ofNat (a.mul s)) :=
        congrArg Int.ofNat scaled
      Exists.intro (Quaternion.scale (Int.ofNat (k.mul a)) r)
        ((Quaternion.scale_mul r (Int.ofNat b) (Int.ofNat (k.mul a))).trans
          (congrArg (fun c : Int => Quaternion.scale c r) cast))))

public def IsLeastCommonMultiple (a b l : Nat) : Prop :=
  And (Dvd a l) (And (Dvd b l) (∀ s, Dvd a s → Dvd b s → Dvd l s))

private theorem common_multiple_from_coprime (g u v : Nat)
    (hg : Nat.lt Nat.zero g) (hc : Eq (gcd u v) Nat.one) :
    IsLeastCommonMultiple (g.mul u) (g.mul v) ((g.mul u).mul v) :=
  And.intro (Exists.intro v rfl)
    (And.intro (Exists.intro u (Nat.mul_right_comm g u v))
      (fun s hu hv => hu.elim (fun w hw => hv.elim (fun t ht =>
        have scaled : Eq (g.mul (v.mul t)) (g.mul (u.mul w)) :=
          (Nat.mul_assoc g v t).symm.trans
            (ht.symm.trans (hw.trans (Nat.mul_assoc g u w)))
        have canc := Nat.eq_of_mul_eq_mul_left hg scaled
        have dt : Dvd u t := dvd_of_dvd_mul_of_gcd_eq_one hc (Exists.intro w canc)
        dt.elim (fun k hk => Exists.intro k
          (ht.trans ((congrArg (g.mul v).mul hk).trans
            ((Nat.mul_assoc (g.mul v) u k).symm.trans
              (congrArg (fun z : Nat => z.mul k) (Nat.mul_right_comm g v u))))))))))

private theorem square_mul_factors (a b : Nat) :
    Eq ((a.mul b).mul (a.mul b)) ((a.mul a).mul (b.mul b)) :=
  (Nat.mul_assoc a b (a.mul b)).trans
    ((congrArg a.mul (Nat.mul_left_comm b a b)).trans (Nat.mul_assoc a a (b.mul b)).symm)

/-- A positive binary least common multiple has the exact square property. -/
public theorem exists_lcm_and_square (x y : Nat)
    (hx : Nat.lt Nat.zero x) (hy : Nat.lt Nat.zero y) :
    Exists (fun l : Nat => And (Nat.lt Nat.zero l)
      (And (IsLeastCommonMultiple x y l)
        (IsLeastCommonMultiple (x.mul x) (y.mul y) (l.mul l)))) :=
  let g := gcd x y
  have hg : Nat.lt Nat.zero g := Nat.pos_of_ne_zero (fun e =>
    (gcd_dvd_left x y).elim (fun k hk => Nat.ne_zero_of_lt hx
      (hk.trans ((congrArg (fun z : Nat => z.mul k) e).trans (Nat.zero_mul k)))))
  (gcd_dvd_left x y).elim (fun u hxu => (gcd_dvd_right x y).elim (fun v hyv =>
    have hu : Nat.lt Nat.zero u := Nat.pos_of_ne_zero (fun e => Nat.ne_zero_of_lt hx
      (hxu.trans ((congrArg g.mul e).trans (Nat.mul_zero g))))
    have hv : Nat.lt Nat.zero v := Nat.pos_of_ne_zero (fun e => Nat.ne_zero_of_lt hy
      (hyv.trans ((congrArg g.mul e).trans (Nat.mul_zero g))))
    let f := gcd u v
    have dx : Dvd (g.mul f) x := (gcd_dvd_left u v).elim (fun k hk =>
      Exists.intro k (hxu.trans ((congrArg g.mul hk).trans (Nat.mul_assoc g f k).symm)))
    have dy : Dvd (g.mul f) y := (gcd_dvd_right u v).elim (fun k hk =>
      Exists.intro k (hyv.trans ((congrArg g.mul hk).trans (Nat.mul_assoc g f k).symm)))
    have hc : Eq (gcd u v) Nat.one := (dvd_gcd dx dy).elim (fun k hk => dvd_one
      (Exists.intro k (Nat.eq_of_mul_eq_mul_left hg
        ((Nat.mul_one g).trans (hk.trans (Nat.mul_assoc g f k))))))
    let l := (g.mul u).mul v
    have base := common_multiple_from_coprime g u v hg hc
    have first : IsLeastCommonMultiple x y l :=
      Eq.subst (motive := fun z => IsLeastCommonMultiple z y l) hxu.symm
        (Eq.subst (motive := fun z => IsLeastCommonMultiple (g.mul u) z l) hyv.symm base)
    have hc2 : Eq (gcd (u.mul u) (v.mul v)) Nat.one :=
      common_divisor_squares u v (gcd (u.mul u) (v.mul v)) hc
        (gcd_dvd_left (u.mul u) (v.mul v)) (gcd_dvd_right (u.mul u) (v.mul v))
    have sq := common_multiple_from_coprime (g.mul g) (u.mul u) (v.mul v)
      (mul_pos hg hg) hc2
    have ex : Eq (x.mul x) ((g.mul g).mul (u.mul u)) :=
      (Eq.map₂ Nat.mul hxu hxu).trans (square_mul_factors g u)
    have ey : Eq (y.mul y) ((g.mul g).mul (v.mul v)) :=
      (Eq.map₂ Nat.mul hyv hyv).trans (square_mul_factors g v)
    have el : Eq (l.mul l) (((g.mul g).mul (u.mul u)).mul (v.mul v)) :=
      (square_mul_factors (g.mul u) v).trans
        (congrArg (fun z : Nat => z.mul (v.mul v)) (square_mul_factors g u))
    have second : IsLeastCommonMultiple (x.mul x) (y.mul y) (l.mul l) :=
      Eq.subst (motive := fun z => IsLeastCommonMultiple (x.mul x) (y.mul y) z) el.symm
        (Eq.subst (motive := fun z => IsLeastCommonMultiple (x.mul x) z
            (((g.mul g).mul (u.mul u)).mul (v.mul v))) ey.symm
          (Eq.subst (motive := fun z => IsLeastCommonMultiple z
              ((g.mul g).mul (v.mul v)) (((g.mul g).mul (u.mul u)).mul (v.mul v))) ex.symm sq))
    Exists.intro l (And.intro (mul_pos (mul_pos hg hu) hv) (And.intro first second))))

public def PositiveDenominators (xs : NatList) : Prop :=
  NatList.rec True (fun head _ rest => And (Nat.lt Nat.zero head) rest) xs

public def AllDenominatorsDivide (xs : NatList) (s : Nat) : Prop :=
  NatList.rec True (fun head _ rest => And (Dvd head s) rest) xs

public def SquareDenominators (xs : NatList) : NatList :=
  NatList.rec NatList.nil (fun head _ rest => NatList.cons (head.mul head) rest) xs

/-- A positive finite word's literal clearing scales are exactly the
multiples of one least scale, whose square has the same universal property
for the squared prefix denominators. -/
public theorem all_prefix_lcm_and_square (xs : NatList) (hp : PositiveDenominators xs) :
    Exists (fun l : Nat => And (Nat.lt Nat.zero l)
      (And (∀ s, Iff (AllDenominatorsDivide xs s) (Dvd l s))
        (∀ s, Iff (AllDenominatorsDivide (SquareDenominators xs) s) (Dvd (l.mul l) s)))) :=
  (NatList.rec (motive := fun ys => PositiveDenominators ys →
    Exists (fun l : Nat => And (Nat.lt Nat.zero l)
      (And (∀ s, Iff (AllDenominatorsDivide ys s) (Dvd l s))
        (∀ s, Iff (AllDenominatorsDivide (SquareDenominators ys) s) (Dvd (l.mul l) s)))))
    (fun _ => Exists.intro Nat.one (And.intro (Nat.succ_le_succ (Nat.zero_le Nat.zero))
      (And.intro (fun s => Iff.intro (fun _ => Exists.intro s (Nat.one_mul s).symm) (fun _ => True.intro))
        (fun s => Iff.intro (fun _ => Eq.subst (motive := fun z => Dvd z s) (Nat.mul_one Nat.one).symm
          (Exists.intro s (Nat.one_mul s).symm)) (fun _ => True.intro)))))
    (fun b tail ih pos => (ih pos.2).elim (fun m hm =>
      (exists_lcm_and_square b m pos.1 hm.1).elim (fun l hl =>
        Exists.intro l (And.intro hl.1 (And.intro
          (fun s => Iff.intro
            (fun h => hl.2.1.2.2 s h.1 ((hm.2.1 s).mp h.2))
            (fun h => And.intro (dvd_trans hl.2.1.1 h)
              ((hm.2.1 s).mpr (dvd_trans hl.2.1.2.1 h))))
          (fun s => Iff.intro
            (fun h => hl.2.2.2.2 s h.1 ((hm.2.2 s).mp h.2))
            (fun h => And.intro (dvd_trans hl.2.2.1 h)
              ((hm.2.2 s).mpr (dvd_trans hl.2.2.2.1 h))))))))) xs) hp

/-- The Euclidean quotient of invariant norm reduction is the exact denominator square. -/
public theorem reduced_denominator_square_quotient (N M a b : Nat)
    (hb : Nat.lt Nat.zero b) (hm : Not (Eq M Nat.zero))
    (hg : Eq (gcd b a) Nat.one)
    (h : Eq (N.mul (b.mul b)) (M.mul (a.mul a))) :
    Eq (b.mul b) (divMod M (gcd M N)).quotient :=
  let g := gcd M N
  have factor : Eq (g.mul (b.mul b)) M :=
    reduced_denominator_square_gcd N M a b hb hm hg h
  have hpos : Nat.lt Nat.zero g := Nat.pos_of_ne_zero (fun e =>
    hm (factor.symm.trans
      ((congrArg (fun d : Nat => d.mul (b.mul b)) e).trans (Nat.zero_mul (b.mul b)))))
  have hrem : Eq (divMod M g).remainder Nat.zero :=
    (dvd_iff_remainder_zero M g hpos).mp (Exists.intro (b.mul b) factor.symm)
  have exactDiv : Eq M (g.mul (divMod M g).quotient) :=
    (divMod_spec M g hpos).1.trans
      ((congrArg (Nat.add (g.mul (divMod M g).quotient)) hrem).trans (Nat.add_zero _))
  Nat.eq_of_mul_eq_mul_left hpos (factor.trans exactDiv)

end D5.S3.Quantum.AURICOmega.PrimitiveNormGuard
