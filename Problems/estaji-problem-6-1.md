---
slug: estaji-problem-6-1
bibkey: estaji2026nabsorbingideals
doi: null
url: https://arxiv.org/html/2611.26977v1#S6
triage: theorem
motivation_gids:
  - D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.result
---

## Problem

Estaji, arXiv:2611.26977v1, Problem 6.1 asks whether every \(n\)-absorbing non-\(z\) ideal \(I\) of \(C(X,\mathbb R)\) equals \(Q\cap\bigcap_{i<k}(f_i)\) with \(Q\) an \(n\)-absorbing \(z\)-ideal. The source leaves the positive order arbitrary. At each such order the forward assertion quantifies over Tychonoff spaces \(X\) and ideals \(I\) of \(C(X,\mathbb R)\). The existential choices are \(k\in\mathbb N\), \(Q\), and \(f\colon\mathrm{Fin}(k)\to C(X,\mathbb R)\). Each \((f_i)\) is a singleton span. The empty intersection is the whole ring.

## Motivation

Zero sets control membership in a \(z\)-ideal. The question is whether finitely many principal factors account for the failure of that rule in an absorbing ideal. The usual real line provides a counterexample at every positive order.

## Gap

Corollary 5.5 supplies non-\(z\) primes when \(X\) is not a \(P\)-space. Proposition 5.7 treats a principal ideal that is itself \(n\)-absorbing. The representation question allows arbitrary principal factors and requires an obstruction to every finite choice.

## Route

Let \(u(x)=|x|\) and put \(b(x)=e^{-1/|x|}\) off zero, with \(b(0)=0\). A continuous multiplier with \(u^m=gb\) would satisfy \(g(x)=x^me^{1/x}\) for \(x>0\), which diverges at zero. Prime ideal separation supplies \(P\) containing \(b\) and avoiding all powers of \(u\). Their equal zero sets give the non-\(z\) property. Primeness gives absorption at every positive order.

If \(P=(f)\), then \(Z(f)=\{0\}\) since \(b\in P\) and a nowhere-zero generator would be a unit. Primeness and \((\sqrt{|f|})^4=f^2\) put \(\sqrt{|f|}\) in \(P\). A continuous factorization \(\sqrt{|f|}=hf\) would force \(h^2|f|=1\) off zero and hence at zero, a contradiction.

## Falsifier

In a proposed equality, each \(f_i\) lies outside \(P\), since membership would force \(P=(f_i)\). The \(z\)-ideal \(Q\) contains \(b\) and therefore \(u\). The product \(u\prod_{i<k}f_i\) belongs to the intersection and lies outside \(P\) by primeness. When \(k=0\) it is \(u\).

## Evidence

`EstajiProblem61Refutation.claim` is the closed proposition `∃ n, 0 < n ∧ ∀ X ∀ I, ...`, with properness and one omitted index in each `IsNAbsorbing` premise. `EstajiProblem61Refutation.result` has the literal type `¬ claim`, so it rules out every positive order for which the source's universal representation could hold. Its proof uses one real prime \(P\) chosen before \(n,k,Q,f\). The concrete counterexample and the source refutation are recorded in the [proof outcome](https://github.com/the-omega-institute/trureturing/issues/36496#issuecomment-7285936449).

The exact scope of the formal result, with `claim` unfolded, is

```lean
¬ (∃ n : ℕ, 0 < n ∧
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X] (I : Ideal C(X, ℝ)),
    IsNAbsorbing I n → ¬ IsZIdeal I →
      ∃ (k : ℕ) (Q : Ideal C(X, ℝ)),
        IsNAbsorbing Q n ∧ IsZIdeal Q ∧
          ∃ f : Fin k → C(X, ℝ), I = Q ⊓ ⨅ i, Ideal.span ({f i} : Set C(X, ℝ)))
```

## Triage

### What the settlement shows

The representation fails at every positive order even with the absorption requirement on \(Q\) dropped. By Corollary 5.5 the original forward implication holds vacuously on `P`-spaces, where every ideal is a `z`-ideal. Problems 6.2 and 6.3 ask about the zero-set criterion for an intersection already given, so this refutation leaves those questions separate.

## ASSUMED-UNVERIFIED

The source gives no measure of simplicity, and the example comes with no minimality claim. Publication priority beyond the sources identified in the [problem record](https://github.com/the-omega-institute/trureturing/issues/36496) is outside the result.
