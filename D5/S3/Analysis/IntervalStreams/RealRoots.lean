/- GID: D5/S3/Analysis/IntervalStreams/RealRoots
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/RealRoots
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: All real roots of a nonzero polynomial with rational coefficients, isolated in computed rational intervals and found by bisection, with their number, distance and multiplicities, and the factorization of the polynomial by the multiplicity of its roots. -/

module
prelude
public import OmegaMath.Arithmetic.RootIsolation.RealFactorization

/-! The real roots of a nonzero polynomial with rational coefficients.

A polynomial `p` is the list of its coefficients, constant coefficient first. A real number is an
ordered nested sequence of rational intervals `x` of width at most `2^-k` at level `k`, and two of
them are equal when they overlap at every level. `IsRoot p x` says that every interval value of `p`
at `x` contains zero.

`separablePart p` is the quotient of `p` by the greatest common divisor of `p` and its derivative.
`realRoots p hp` is a computed list of rational intervals, and `realRoot p I` is the sequence found
by bisection in the interval `I` of this list. `multiplicity p I` and `rootGap p hp` are a computed
natural and a computed rational number. `toReal p` is `p` as a polynomial over the real numbers.
`HasMultiplicity p x m` says that the divided-power derivatives of `p` of all orders below `m`
vanish at `x` and that some interval value of the one of order `m` avoids zero.

`separableParts p` is a computed list of polynomials `[q₁, ..., qₙ]`, and `separableFactor p i` is
its entry `qᵢ₊₁`, which is one beyond the end of the list. `powerProduct [q₁, ..., qₙ] 1` is the
product `q₁ q₂² ... qₙⁿ`, and `lead p` is the highest coefficient of `p`.

The theorems apply proofs from `Omega.RatioPolynomial` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalStreams.RealRoots

open Omega Omega.RatioPolynomial
open Omega.CoeffList (Same coeff linear rootProduct elementarySymmetric)
open Omega.FiniteRatio (Le Lt one)
open Omega.RatioInterval (Inside)
open Omega.RatioInterval.Sequence (IsDyadic Overlap RealNumber)
open Omega.RatioInterval.Sequence.RealNumber (Equal ofRatio ring)

variable {p : Omega.List FiniteRatio}

/-- All real roots of a nonzero polynomial. The computed list of intervals is in increasing order,
each strictly to the left of all later ones. For each interval `I` of the list the sequence found by
bisection is a real root of `p`, stays inside `I`, and equals every real root of `p` in `I`. Every
real root of `p` equals the root of exactly one interval of the list. -/
theorem all_real_roots_isolated (hp : Omega.Not (Same ratios p Omega.List.nil)) :
    Omega.And (Ascending (realRoots p hp))
      (Omega.And
        (∀ I, Omega.List.Mem I (realRoots p hp) → Omega.And (Lt I.lower I.upper)
          (Omega.And
            (Omega.And (IsRoot p (realRoot p I)) (∀ k, Inside (realRoot p I k) I))
            (∀ x, IsRoot p x → (∀ k, RatioInterval.Overlap (x k) I) →
              Overlap x (realRoot p I))))
        (∀ x, IsRoot p x → Omega.Exists (fun I =>
          Omega.And (Omega.List.Mem I (realRoots p hp))
            (Omega.And (Overlap x (realRoot p I))
              (∀ J, Omega.List.Mem J (realRoots p hp) → Overlap x (realRoot p J) →
                Omega.Eq J I))))) :=
  realRoots_spec hp

/-- Where the signs change. The separable part divides `p` and has the same real roots as `p`. Each
computed interval lies between the two Cauchy bounds of the separable part, and the separable part
has opposite strict signs at its ends. The polynomial `p` need not change its sign there. -/
theorem sign_changes_of_separable_part (hp : Omega.Not (Same ratios p Omega.List.nil)) :
    Omega.And
      (Omega.And (polynomials.Divides (separablePart p) p)
        (∀ x, Omega.Iff (IsRoot (separablePart p) x) (IsRoot p x)))
      (∀ {I : RatioInterval}, Omega.List.Mem I (realRoots p hp) →
        Omega.And (Inside I (symmetric (rootBound (separablePart p))))
          (Omega.And (Lt I.lower I.upper)
            (StrictSignChange (value (separablePart p)) I))) :=
  Omega.And.intro
    (Omega.And.intro (separablePart_divides p) (fun x => isRoot_separablePart_iff hp x))
    (fun m => realRoots_change hp m)

/-- The length of the computed list is the number of different real roots. A list that contains
every real root once, up to equality, has this length, and a list of real roots no two of which are
equal is at most as long. The length is at most the degree of the separable part and at most the
degree of `p`; the size of a polynomial is its degree plus one. -/
theorem number_of_real_roots (hp : Omega.Not (Same ratios p Omega.List.nil)) :
    Omega.And
      (Omega.And
        (∀ {X : Omega.List (Omega.Nat → RatioInterval)}, IsRootList p X →
          Omega.Eq X.length (realRoots p hp).length)
        (∀ {Y : Omega.List (Omega.Nat → RatioInterval)},
          (∀ x, Omega.List.Mem x Y → IsRoot p x) →
          Omega.List.Pairwise (fun x y => Omega.Not (Overlap x y)) Y →
            Omega.Nat.le Y.length (realRoots p hp).length))
      (Omega.And (Omega.Nat.lt (realRoots p hp).length (size (separablePart p)))
        (Omega.Nat.lt (realRoots p hp).length (size p))) :=
  Omega.And.intro
    (Omega.And.intro (fun h => h.length_eq_realRoots hp)
      (fun root distinct => length_le_realRoots hp root distinct))
    (length_realRoots_lt_size hp)

/-- Two real roots are equal or a computed distance apart. The rational number `rootGap p hp` is
positive, and of two real roots `x` and `y` of `p` either both are equal, or `y` is at least this
distance to the right of `x`, or at least this distance to its left. -/
theorem roots_equal_or_separated (hp : Omega.Not (Same ratios p Omega.List.nil)) :
    Omega.And (Lt FiniteRatio.zero (rootGap p hp))
      (∀ {x y : Omega.Nat → RatioInterval}, IsRoot p x → IsRoot p y →
        Omega.Or (Overlap x y)
          (Omega.Or (∀ k, Le ((x k).lower.add (rootGap p hp)) (y k).upper)
            (∀ k, Le ((y k).lower.add (rootGap p hp)) (x k).upper))) :=
  Omega.And.intro (separation p hp).gap_pos (fun hx hy => (hx.overlap_or_rootGap hp hy).right)

/-- The computed multiplicities. For every interval `I` of the list the number `multiplicity p I`
is the multiplicity of the real root of `p` in `I`. A real number `x` has the multiplicity
`m + 1` exactly when `(X - x)^(m+1)` divides `p` over the real numbers and `(X - x)^(m+2)` does
not. -/
theorem multiplicities_computed (hp : Omega.Not (Same ratios p Omega.List.nil)) :
    Omega.And
      (∀ {I : RatioInterval}, Omega.List.Mem I (realRoots p hp) →
        HasMultiplicity p (realRoot p I) (multiplicity p I))
      (∀ (x : RealNumber) (m : Omega.Nat),
        Omega.Iff (HasMultiplicity p x.val m.succ)
          (Omega.And
            (realPolynomials.Divides
              (realPolynomials.toCommSemiringOps.pow (linear ring x) m.succ) (toReal p))
            (Omega.Not (realPolynomials.Divides
              (realPolynomials.toCommSemiringOps.pow (linear ring x) m.succ.succ)
              (toReal p))))) :=
  Omega.And.intro (fun m => hasMultiplicity_realRoot hp m) (hasMultiplicity_iff_divides hp)

/-- The factorization by multiplicity. A nonzero polynomial `p` is its highest coefficient times
`q₁ q₂² ... qₙⁿ` for the computed list `[q₁, ..., qₙ]`. Every factor has the highest coefficient
one, and only constants have a square that divides it. Any two different factors `q` and `r` satisfy
`u q + v r = 1` for some polynomials `u` and `v`. The real roots of `qₘ` are exactly the real
numbers at which `p` has the multiplicity `m`. -/
theorem factorization_by_multiplicity (hp : Omega.Not (Same ratios p Omega.List.nil)) :
    Omega.And
      (Same ratios p (polynomials.mul (CoeffList.C (lead p))
        (powerProduct (separableParts p) Omega.Nat.one)))
      (Omega.And
        (∀ i, Omega.And (FiniteRatio.Equivalent (lead (separableFactor p i)) one)
          (∀ d, polynomials.Divides (polynomials.mul d d) (separableFactor p i) →
            polynomials.Divides d polynomials.one))
        (Omega.And
          (∀ {i j : Omega.Nat}, Omega.Not (Omega.Eq i j) →
            polynomials.Comaximal (separableFactor p i) (separableFactor p j))
          (∀ (x : Omega.Nat → RatioInterval) (i : Omega.Nat),
            Omega.Iff (IsRoot (separableFactor p i) x) (HasMultiplicity p x i.succ)))) :=
  have parts := isSeparableDecomposition hp
  Omega.And.intro (eqv_powerProduct hp)
    (Omega.And.intro
      (fun i => Omega.And.intro (parts.lead_eq_one i)
        ((FieldPolynomial.separable_iff_squares fieldTest rationalFieldLaws torsionFree _).mp
          (parts.separable_entry rationalFieldLaws i)))
      (Omega.And.intro (fun ij => parts.comaximal rationalFieldLaws ij)
        (isRoot_separableFactor_iff hp)))

/-- The multiplicities of the computed real roots add up to at most the degree, and to the degree
exactly when `p` is a constant times a product of linear factors over the real numbers. -/
theorem total_multiplicity (hp : Omega.Not (Same ratios p Omega.List.nil)) :
    Omega.And (Omega.Nat.le (total (multiplicity p) (realRoots p hp)) (degree p))
      (Omega.Iff (Omega.Eq (total (multiplicity p) (realRoots p hp)) (degree p))
        (Omega.Exists (fun a => Omega.Exists (fun K => realPolynomials.eqv (toReal p)
          (realPolynomials.mul (CoeffList.C a) (rootProduct ring K)))))) :=
  Omega.And.intro (total_multiplicity_le_degree hp) (total_multiplicity_eq_degree_iff hp)

/-- The elementary symmetric functions of the roots. Let the multiplicities add up to the degree
`n`, and let `k + j = n`. Then the elementary symmetric function of degree `j` of the computed real
roots, each repeated by its multiplicity, is `(-1)^j` times the coefficient of `p` of degree `k`
divided by the one of degree `n`. The case `j = 1` is the sum and the case `j = n` the product of
the roots. -/
theorem symmetric_functions_of_roots (hp : Omega.Not (Same ratios p Omega.List.nil))
    (all : Omega.Eq (total (multiplicity p) (realRoots p hp)) (degree p)) {k j : Omega.Nat}
    (e : Omega.Eq (k.add j) (degree p)) :
    Equal (elementarySymmetric ring (repeatedRoots p hp) j)
      (ofRatio ((ratios.pow one.neg j).mul
        ((coeff ratios p k).mul (coeff ratios p (degree p)).inv))) :=
  elementarySymmetric_repeatedRoots hp all e

end D5.S3.Analysis.IntervalStreams.RealRoots
