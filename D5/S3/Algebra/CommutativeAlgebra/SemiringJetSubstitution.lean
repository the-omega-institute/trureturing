/- GID: D5/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/SemiringJetSubstitution
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Jets of every order over any commutative semiring, and the coefficients obtained by substituting a jet into a polynomial, expressed by divided-power derivatives. -/

module
prelude
public import OmegaMath.Algebra.Semiring.Jet2

/-! Substituting a jet into a polynomial over a commutative semiring.

The coefficients lie in a commutative semiring, so nothing is subtracted or divided. The semiring is
given by its operations `R` and a relation `R.eqv` that plays the part of equality. The natural
numbers are an example.

A jet of order `n` is a sequence of coefficients of which only those of the degrees `0, ..., n` are
compared. Sums are taken degree by degree, and products are Cauchy products. `jets R n` is the
semiring of these jets, `const R c` is the constant `c` and `eta R` the increment `η`, with
coefficient one in degree one and zero elsewhere.

A polynomial is the finite list of its coefficients, starting with the constant one. `coeff R p k`
is the coefficient of degree `k`, `eval R p x` the value at `x`, and
`aeval (jets R n) (const R) p a` the value of `p` at the jet `a`. The divided-power derivative
`hasse R k p` of order `k` sends `c X^m` to `binomial(m, k) c X^(m - k)`.

The theorems apply proofs from `Omega.SemiringJet` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.CommutativeAlgebra.SemiringJetSubstitution

open Omega
open Omega.CoeffList (aeval eval coeff hasse)
open Omega.SemiringJet (jets const eta truncate)

universe u

variable {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation}

/-- The jets of order `n` over a commutative semiring form a commutative semiring in which
constants are added and multiplied as in the coefficients. The coefficient of degree `k` of a
product `a b` is the sum of `a i b (k - i)` over `i ≤ k`. -/
theorem jet_semiring (law : R.Laws) (n : Omega.Nat) :
    Omega.And (jets R n).Laws
      (Omega.And (R.IsHom (jets R n) (const R))
        (∀ (a b : Omega.Nat → A) (k : Omega.Nat),
          R.eqv ((jets R n).mul a b k)
            (R.sum (fun i => R.mul (a i) (b (k.sub i))) k.succ))) :=
  Omega.And.intro (SemiringJet.jetsLaws law n)
    (Omega.And.intro (SemiringJet.const_isHom law n) (SemiringJet.mul_apply_eq_sum law))

/-- Substituting the increment. In the jets of order `n` the value `p(η)` has the coefficients of
`p`, and for every `x` the value `p(x + η)` has in each degree `k ≤ n` the coefficient `p^[k](x)`,
the value at `x` of the divided-power derivative of order `k`. -/
theorem increment_substitution (law : R.Laws) (n : Omega.Nat) (p : Omega.List A) :
    Omega.And
      ((jets R n).eqv (aeval (jets R n) (const R) p (eta R)) (coeff R p))
      (∀ x : A,
        (jets R n).eqv (aeval (jets R n) (const R) p ((jets R n).add (const R x) (eta R)))
          (fun k => eval R (hasse R k p) x)) :=
  Omega.And.intro (SemiringJet.aeval_increment law n p)
    (SemiringJet.aeval_add_increment law n p)

/-- Substituting an arbitrary jet. The formula that the coefficient of degree `k ≤ n` of `p(r + d)`
is the sum of `p^[j](r) (d^j)_k` over `j ≤ k` holds for all polynomials `p` and all `r` exactly when
the jet `d` has the constant coefficient zero. -/
theorem jet_substitution_iff (law : R.Laws) (n : Omega.Nat) (d : Omega.Nat → A) :
    Omega.Iff
      (∀ (p : Omega.List A) (r : A),
        (jets R n).eqv (aeval (jets R n) (const R) p ((jets R n).add (const R r) d))
          (fun k => R.sum (fun j => R.mul (eval R (hasse R j p) r) ((jets R n).pow d j k))
            k.succ))
      (R.eqv (d 0) R.zero) :=
  SemiringJet.aeval_jet_iff law n d

/-- The case of order two written out. If the jet `d` has the constant coefficient zero, then
`p(r + d)` has the coefficients `p(r)`, `p^[1](r) d₁` and `p^[1](r) d₂ + p^[2](r) d₁²` in the
degrees zero, one and two. -/
theorem order_two_substitution (law : R.Laws) (p : Omega.List A) (r : A) {d : Omega.Nat → A}
    (start : R.eqv (d 0) R.zero) :
    Omega.And
      (R.eqv (aeval (jets R 2) (const R) p ((jets R 2).add (const R r) d) 0) (eval R p r))
      (Omega.And
        (R.eqv (aeval (jets R 2) (const R) p ((jets R 2).add (const R r) d) 1)
          (R.mul (eval R (hasse R 1 p) r) (d 1)))
        (R.eqv (aeval (jets R 2) (const R) p ((jets R 2).add (const R r) d) 2)
          (R.add (R.mul (eval R (hasse R 1 p) r) (d 2))
            (R.mul (eval R (hasse R 2 p) r) (R.mul (d 1) (d 1)))))) :=
  SemiringJet.aeval_jet_order_two law p r start

/-- Over a commutative ring the jets of order two are the second-order jets `a₀ + a₁η + a₂η²`.
Keeping the coefficients of the degrees zero, one and two sends exactly the equal jets to equal
ones, reaches every second-order jet, and respects constants, the increment, sums and products. -/
theorem order_two_jets_are_second_order_jets {B : Type} {relationB : B → B → Prop}
    {r : CommRingOps B relationB} (law : r.Laws) :
    Omega.And
      (∀ a b : Omega.Nat → B, Omega.Iff ((jets r.toCommSemiringOps 2).eqv a b)
        (RingJet2.Equivalent r (truncate a) (truncate b)))
      (Omega.And
        (∀ a : RingJet2 B, Omega.Exists fun b : Omega.Nat → B => Omega.Eq (truncate b) a)
        (Omega.And
          (∀ c : B, Omega.Eq (truncate (const r.toCommSemiringOps c)) (RingJet2.const r c))
          (Omega.And
            (Omega.Eq (truncate (eta r.toCommSemiringOps)) (RingJet2.eta r))
            (Omega.And
              (∀ a b : Omega.Nat → B,
                Omega.Eq (truncate ((jets r.toCommSemiringOps 2).add a b))
                  (RingJet2.add r (truncate a) (truncate b)))
              (∀ a b : Omega.Nat → B,
                RingJet2.Equivalent r (truncate ((jets r.toCommSemiringOps 2).mul a b))
                  (RingJet2.mul r (truncate a) (truncate b))))))) :=
  Omega.And.intro (SemiringJet.truncate_equivalent_iff r)
    (Omega.And.intro (SemiringJet.exists_truncate_eq r)
      (Omega.And.intro (SemiringJet.truncate_const r)
        (Omega.And.intro (SemiringJet.truncate_eta r)
          (Omega.And.intro (SemiringJet.truncate_add r) (SemiringJet.truncate_mul law)))))

end D5.S3.Algebra.CommutativeAlgebra.SemiringJetSubstitution
