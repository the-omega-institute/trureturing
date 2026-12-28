/- GID: D5/S3/Algebra/RootDifferenceProducts
   generality: G
   mirror-B: D5/B/S3/Algebra/RootDifferenceProducts
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The discriminant of two lists of roots together is the product of both discriminants and the square of the product of all differences between the lists. -/

module
prelude
public import OmegaMath.Algebra.RootLists
public import OmegaMath.Arithmetic.SplitPair
public import OmegaMath.Arithmetic.DoubleRootBudget

/-! Products of root differences, and two families of polynomials with roots that approach each
other.

`discriminant r l` is the product of the squared differences over all unordered pairs of positions
in the list `l`, and `crossProduct r l m` is the product of all differences between an entry of `l`
and an entry of `m`. For lists of roots the first is the discriminant and the second the resultant
of the monic polynomials, both given by the roots. Repeated entries are allowed.

The family of the second and the third theorem has the roots `1-h`, `3` in the first list and
`1+h`, `5` in the second one. The number `h = m/n` is a quotient of integers and all entries are
multiplied by `n`, so a sum of `k`-th powers is multiplied by `n ^ k`.

The theorems apply proofs from `Omega.RootLists`, `Omega.SplitPair` and `Omega.DoubleRootBudget` of
OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.RootDifferenceProducts

open Omega

/-- Over any commutative ring the discriminant of two lists of roots together is the product of both
discriminants and of the square of the product of all differences between the lists. The value of
the monic polynomial with all these roots is the product of the values of the two factors. -/
theorem discriminant_of_two_lists {A : Type} {relation : A → A → Prop}
    (r : CommRingOps A relation) (law : r.Laws) (l m : Omega.List A) :
    Omega.And
      (r.eqv (RootLists.discriminant r (l.append m))
        (r.mul (r.mul (RootLists.discriminant r l) (RootLists.discriminant r m))
          (r.square (RootLists.crossProduct r l m))))
      (∀ x : A, r.eqv (RootLists.crossProduct r (.cons x .nil) (l.append m))
        (r.mul (RootLists.crossProduct r (.cons x .nil) l)
          (RootLists.crossProduct r (.cons x .nil) m))) :=
  Omega.And.intro (RootLists.discriminant_append r law l m)
    (fun x => RootLists.value_append r law x l m)

/-- The differences between the lists `1-h`, `3` and `1+h`, `5` have the product
`-4h(4+h)(2-h)`. For `0 ≤ h ≤ 1/4` its absolute value is at least `119h/4`. With `h = m/n` the
equation is multiplied by `n⁴`, and the inequality reads `119 m n² ≤ 16 m (4n+m)(2n-m)`. -/
theorem split_pair_difference_product (m n : Omega.Int) :
    Omega.And
      (Omega.Eq (RootLists.crossProduct intRing (SplitPair.first m n) (SplitPair.second m n))
        ((((Omega.Int.ofNat 4).mul (m.mul n)).mul (((Omega.Int.ofNat 4).mul n).add m)).mul
          (((Omega.Int.ofNat 2).mul n).sub m)).neg)
      (Omega.Int.NonNeg m → ((Omega.Int.ofNat 4).mul m).le n →
        ((Omega.Int.ofNat 119).mul (m.mul (n.mul n))).le (((Omega.Int.ofNat 16).mul m).mul
          ((((Omega.Int.ofNat 4).mul n).add m).mul (((Omega.Int.ofNat 2).mul n).sub m)))) :=
  Omega.And.intro (SplitPair.crossProduct_eq m n) (SplitPair.crossProduct_lower m n)

/-- The power sums of the lists `1-h`, `3` and `1+h`, `5`. The first two power sums of the single
lists are `4-h`, `10-2h+h²`, `6+h` and `26+2h+h²`. The first four power sums of all four roots are
`10`, `36+2h²`, `154+6h²` and `708+12h²+2h⁴`, without a term of first order. With `h = m/n` the
power sum of order `k` is multiplied by `n ^ k`. -/
theorem split_pair_power_sums (m n : Omega.Int) :
    Omega.And
      (Omega.And
        (Omega.Eq (SplitPair.powerSum 1 (SplitPair.first m n)) (((Omega.Int.ofNat 4).mul n).sub m))
        (Omega.And
          (Omega.Eq (SplitPair.powerSum 2 (SplitPair.first m n))
            ((((Omega.Int.ofNat 10).mul (n.mul n)).sub
              ((Omega.Int.ofNat 2).mul (m.mul n))).add (m.mul m)))
          (Omega.And
            (Omega.Eq (SplitPair.powerSum 1 (SplitPair.second m n))
              (((Omega.Int.ofNat 6).mul n).add m))
            (Omega.Eq (SplitPair.powerSum 2 (SplitPair.second m n))
              ((((Omega.Int.ofNat 26).mul (n.mul n)).add
                ((Omega.Int.ofNat 2).mul (m.mul n))).add (m.mul m))))))
      (Omega.And
        (Omega.Eq (SplitPair.powerSum 1 ((SplitPair.first m n).append (SplitPair.second m n)))
          ((Omega.Int.ofNat 10).mul n))
        (Omega.And
          (Omega.Eq (SplitPair.powerSum 2 ((SplitPair.first m n).append (SplitPair.second m n)))
            (((Omega.Int.ofNat 36).mul (n.mul n)).add ((Omega.Int.ofNat 2).mul (m.mul m))))
          (Omega.And
            (Omega.Eq (SplitPair.powerSum 3 ((SplitPair.first m n).append (SplitPair.second m n)))
              (n.mul (((Omega.Int.ofNat 154).mul (n.mul n)).add
                ((Omega.Int.ofNat 6).mul (m.mul m)))))
            (Omega.Eq (SplitPair.powerSum 4 ((SplitPair.first m n).append (SplitPair.second m n)))
              ((((Omega.Int.ofNat 708).mul ((n.mul n).mul (n.mul n))).add
                ((Omega.Int.ofNat 12).mul ((m.mul m).mul (n.mul n)))).add
                ((Omega.Int.ofNat 2).mul ((m.mul m).mul (m.mul m)))))))) :=
  Omega.And.intro (SplitPair.separate_powerSums m n) (SplitPair.joint_powerSums m n)

/-- A positive error budget for values does not separate a double root from two simple roots. Over
any commutative ring `z²` and `z² - e²` differ by the constant `e²`, have equal increments, and the
second one is `(z-e)(z+e)`. For every positive rational budget `b` there is a positive rational `e`
with `e² ≤ b` and `e ≠ -e`. -/
theorem double_root_within_every_budget :
    Omega.And
      (∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation), r.Laws →
        ∀ e z t : A,
          Omega.And
            (r.eqv (r.sub (r.square z) (DoubleRootBudget.split r e z)) (r.square e))
            (Omega.And
              (r.eqv (r.sub (DoubleRootBudget.split r e (r.add z t))
                  (DoubleRootBudget.split r e z))
                (r.sub (r.square (r.add z t)) (r.square z)))
              (r.eqv (DoubleRootBudget.split r e z) (r.mul (r.sub z e) (r.add z e)))))
      (∀ b : FiniteRatio, FiniteRatio.Lt .zero b →
        Omega.Exists (fun e : FiniteRatio =>
          Omega.And (FiniteRatio.Lt .zero e) (Omega.And (FiniteRatio.Le (e.mul e) b)
            (Omega.Not (FiniteRatio.Equivalent e e.neg))))) :=
  Omega.And.intro (fun r law => DoubleRootBudget.comparison r law)
    DoubleRootBudget.budget_does_not_separate

end D5.S3.Algebra.RootDifferenceProducts
