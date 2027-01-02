/- GID: D5/S3/Analysis/IntervalStreams/EffectiveNumbers
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/EffectiveNumbers
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Zeros of rational polynomials and Pell fractions have effective interval machines, no computable list contains all effective numbers, and recursive machines reach more numbers than primitive recursive ones. -/

module
prelude
public import OmegaMath.Computability.IntervalMachine.EffectiveRoots
public import OmegaMath.Computability.IntervalMachine.Diagonal

/-! Numbers given by interval machines with coded states and a computable step.

`IsEffective C M` says that the states of `M` have a coding for which the step is computable in the
class `C`, and that the intervals are ordered, nested and at most `2^-k` wide at step `k`. Here `C`
is any class closed under recursion, for example the primitive recursive or the recursive functions.
Two such machines give the same number when their intervals meet at every step, `Overlap M N`.

`root p I` bisects the interval `I` for the sign of the polynomial `p`, whose coefficients are
rational. `quadratic D a b` has the state `(p, q)` and emits the interval between `p / q` and the
next fraction `(a p + D b q) / (b p + a q)`. `pell` is the case `D = 2`, `a = b = 1`.

The theorems apply proofs from `Omega.IntervalMachine` of OmegaMath.
-/

noncomputable section

@[expose] public section

universe u

namespace D5.S3.Analysis.IntervalStreams.EffectiveNumbers

open Omega Omega.Computability Omega.IntervalMachine
open Omega.RatioPolynomial (value)
open Omega.RatioInterval (SignChange)
open Omega.RatioInterval.Sequence (const)

/-- One program for the zeros of all polynomials with rational coefficients. What `root p I` emits
at step `k` is computable as a function of the coefficients, the interval `I` and `k`. For every
ordered interval `I` this machine is effective. If `p` changes its sign across `I`, all its
intervals lie in `I`, `p` changes its sign across each of them, and the value of `p` at it is an
effective machine that overlaps the constant zero at every step. -/
theorem zeros_by_one_program {C : (Omega.Nat → Omega.Nat) → Prop} (closed : RecursionClosed C) :
    Omega.And
      (Computable C (Coding.ratio.list.prod (Coding.interval.prod Coding.nat))
        Coding.interval.option (fun q => (root q.fst q.snd.fst).readout q.snd.snd))
      (∀ {p : Omega.List FiniteRatio} {I : RatioInterval}, RatioInterval.Ordered I →
        Omega.And (IsEffective C (root p I))
          (SignChange (value p) I →
            Omega.And
              (∀ k J, Omega.Eq ((root p I).readout k) (Omega.Option.some J) →
                Omega.And (RatioInterval.Inside J I) (SignChange (value p) J))
              (Omega.And (IsEffective C (polynomial p (root p I)))
                (Overlap (polynomial p (root p I))
                  (Machine.ofStream (const FiniteRatio.zero)))))) :=
  Omega.And.intro (computable_root closed)
    (fun {p} {_} ordered => Omega.And.intro (isEffective_root closed p ordered)
      (fun change => Omega.And.intro (root_enclosure ordered change).right
        (Omega.And.intro (isEffective_polynomial closed p (isEffective_root closed p ordered))
          (polynomial_root ordered change).right)))

/-- When the machines of the fractions of `(a + b√D)^(k+1)` are effective. The step is computable
for all `D`, `a`, `b` and every start, so the conditions concern only the nesting and the width
`2^-k`. For `D ≥ 2`, `a > 0` and `c = D b² - a² > 0` the machine started in `a / b` is an effective
interval machine exactly when `c ≤ 2 a b`. For `q > 0` the Pell machine started in `p / q` is one
exactly when `|p² - 2 q²| ≤ q (p + q)`, which is written as two inequalities. -/
theorem pell_machines_effective_iff {C : (Omega.Nat → Omega.Nat) → Prop}
    (closed : RecursionClosed C) :
    Omega.And
      (∀ (D a b : Omega.Nat) (x : Arithmetic.ContinuedFraction.Convergent),
        (quadratic D a b x).Effective C Coding.interval)
      (Omega.And
        (∀ {D a b c : Omega.Nat}, Omega.Eq ((a.mul a).add c) (D.mul (b.mul b)) →
          Omega.Nat.lt Omega.Nat.zero a → Omega.Nat.lt Omega.Nat.zero c →
          Omega.Nat.le Omega.Nat.one.succ D →
            Omega.Iff (IsEffective C (quadratic D a b ⟨a, b⟩))
              (Omega.Nat.le c ((a.add a).mul b)))
        (∀ {p q : Omega.Nat}, Omega.Nat.lt Omega.Nat.zero q →
          Omega.Iff (IsEffective C (pell ⟨p, q⟩))
            (Omega.And
              (Omega.Nat.le (p.mul p) ((Omega.Nat.one.succ.mul (q.mul q)).add (q.mul (p.add q))))
              (Omega.Nat.le (Omega.Nat.one.succ.mul (q.mul q))
                ((p.mul p).add (q.mul (p.add q))))))) :=
  Omega.And.intro (effective_quadratic closed)
    (Omega.And.intro (fun e ha hc hD => isEffective_quadratic_iff closed e ha hc hD)
      (fun hq => isEffective_pell_iff closed hq))

/-- No computable list contains all effective numbers. For every family of interval sequences that
is computable in `C` in both indices there is an effective interval machine for `C` that overlaps no
machine at all whose readout is a member of the family and is ordered, nested and at most `2^-k`
wide at step `k`. -/
theorem number_outside_effective_list {C : (Omega.Nat → Omega.Nat) → Prop}
    (closed : RecursionClosed C) {F : Omega.Nat → Omega.Nat → RatioInterval}
    (computable : Computable C (Coding.nat.prod Coding.nat) Coding.interval
      (fun q => F q.fst q.snd)) :
    Omega.Exists (fun N : Machine RatioInterval Omega.Nat =>
      Omega.And (IsEffective C N) (∀ n (S : Type u) (M : Machine RatioInterval S),
        IsDyadic M → M.Reads (F n) → Omega.Not (Overlap N M))) :=
  exists_isEffective_overlaps_none closed computable

/-- Recursive machines reach more numbers than primitive recursive ones. Every interval machine that
is effective for the primitive recursive functions is effective for the recursive ones. Some machine
that is effective for the recursive functions overlaps no machine that is effective for the
primitive recursive functions. -/
theorem recursive_number_without_primitive_recursive_machine :
    Omega.And
      (∀ (S : Type u) (M : Machine RatioInterval S),
        IsEffective PrimitiveRecursive M → IsEffective Recursive M)
      (Omega.Exists (fun N : Machine RatioInterval Omega.Nat =>
        Omega.And (IsEffective Recursive N)
          (∀ (S : Type u) (M : Machine RatioInterval S),
            IsEffective PrimitiveRecursive M → Omega.Not (Overlap N M)))) :=
  Omega.And.intro (fun _ _ h => h.mono (fun _ g => recursive_of_primitiveRecursive g))
    exists_recursive_overlaps_no_primitiveRecursive

end D5.S3.Analysis.IntervalStreams.EffectiveNumbers
