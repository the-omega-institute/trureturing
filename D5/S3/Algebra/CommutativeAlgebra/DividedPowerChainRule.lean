/- GID: D5/S3/Algebra/CommutativeAlgebra/DividedPowerChainRule
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/DividedPowerChainRule
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The coefficients of divided-power derivatives over any commutative semiring, and the chain rule of every order for the composite of two polynomials without division by factorials. -/

module
prelude
public import OmegaMath.Algebra.Semiring.OrderTwo

/-! Divided-power derivatives of polynomials and of their composites.

The coefficients lie in a commutative semiring, given by its operations `R` and a relation `R.eqv`
that plays the part of equality. The characteristic is arbitrary. A polynomial is the finite list of
its coefficients, starting with the constant one, and two lists are the same polynomial, `Same R`,
when their coefficients agree in every degree. `poly R` is the semiring of these polynomials and
`comp R p q` is the composite `p(q(X))`.

The divided-power derivative `hasse R k p`, written `p^[k]`, has the coefficient
`binomial(i + k, k) p_(i + k)` in degree `i`. For `k = 1` it is the ordinary derivative.
`increment (poly R) (fun i => hasse R i q) k` is the polynomial `q^[1] T + ... + q^[k] T^k` in a new
variable `T` with polynomials as coefficients.

The theorems apply proofs from `Omega.CoeffList` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.CommutativeAlgebra.DividedPowerChainRule

open Omega
open Omega.CoeffList (Same coeff add mul poly comp hasse increment)

universe u

variable {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation}

/-- The coefficient of degree `i` of `p^[k]` is `binomial(i + k, k)` times the coefficient of degree
`i + k` of `p`. The derivative of order zero is `p` itself. The derivatives of two lists that give
the same polynomial are the same polynomial. -/
theorem derivative_coefficients (law : R.Laws) :
    Omega.And
      (∀ (k : Omega.Nat) (p : Omega.List A) (i : Omega.Nat),
        R.eqv (coeff R (hasse R k p) i)
          (R.nsmul (Omega.Nat.binomial (i.add k) k) (coeff R p (i.add k))))
      (Omega.And (∀ p : Omega.List A, Same R (hasse R 0 p) p)
        (∀ (k : Omega.Nat) (p q : Omega.List A), Same R p q →
          Same R (hasse R k p) (hasse R k q))) :=
  Omega.And.intro (CoeffList.coeff_hasse law)
    (Omega.And.intro (CoeffList.hasse_zero law) (fun k _ _ => CoeffList.hasse_congr law k))

/-- The chain rule of every order. For polynomials `p` and `q` and every `k`, the derivative
`(p ∘ q)^[k]` is the sum over `j ≤ k` of `p^[j] ∘ q` times the coefficient of `T^k` in
`(q^[1] T + ... + q^[k] T^k)^j`. -/
theorem chain_rule (law : R.Laws) (p q : Omega.List A) (k : Omega.Nat) :
    Same R (hasse R k (comp R p q))
      ((poly R).sum
        (fun j => mul R (comp R (hasse R j p) q)
          (coeff (poly R)
            ((poly (poly R)).pow (increment (poly R) (fun i => hasse R i q) k) j) k))
        k.succ) :=
  CoeffList.hasse_comp_eq_sum law p q k

/-- The chain rule of the orders one, two and three, written out. The derivatives of `p ∘ q` are
`(p^[1] ∘ q) q^[1]`, then `(p^[1] ∘ q) q^[2] + (p^[2] ∘ q) (q^[1])²`, then
`(p^[1] ∘ q) q^[3] + 2 (p^[2] ∘ q) q^[1] q^[2] + (p^[3] ∘ q) (q^[1])³`. -/
theorem chain_rule_low_orders (law : R.Laws) (p q : Omega.List A) :
    Omega.And
      (Same R (hasse R 1 (comp R p q)) (mul R (comp R (hasse R 1 p) q) (hasse R 1 q)))
      (Omega.And
        (Same R (hasse R 2 (comp R p q))
          (add R (mul R (comp R (hasse R 1 p) q) (hasse R 2 q))
            (mul R (comp R (hasse R 2 p) q) (mul R (hasse R 1 q) (hasse R 1 q)))))
        (Same R (hasse R 3 (comp R p q))
          (add R
            (add R (mul R (comp R (hasse R 1 p) q) (hasse R 3 q))
              ((poly R).nsmul 2
                (mul R (comp R (hasse R 2 p) q) (mul R (hasse R 1 q) (hasse R 2 q)))))
            (mul R (comp R (hasse R 3 p) q)
              (mul R (hasse R 1 q) (mul R (hasse R 1 q) (hasse R 1 q))))))) :=
  Omega.And.intro (CoeffList.hasse_comp_one law p q)
    (Omega.And.intro (CoeffList.hasse_comp_two law p q) (CoeffList.hasse_comp_three law p q))

end D5.S3.Algebra.CommutativeAlgebra.DividedPowerChainRule
