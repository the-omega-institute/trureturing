---
slug: mandal-mohan-step-five-remark-1-6
bibkey: mandalmohan2026integralmeans
doi: 10.48550/arXiv.2611.32519
triage: theorem
motivation_gids:
  - D5/S3/Arith/GoldenApparition.fibonacci_apparition_entry_point
---

# Mandal and Mohan's Step-Five Fibonacci Sum

## Problem

Remark 1.6 asks about infinitely many odd integers $n$ dividing
$\sum_{i=1}^n F_{r+di}$ for steps $d\ge 5$ with $4\nmid d$.
The $r=0,\ d=5$ slice asks whether, for every natural bound $B$, there
is an odd $n>\max(B,1)$ dividing $\sum_{i=1}^n F_{5i}$.
[Remark 1.6](https://arxiv.org/html/2611.32519v1#S1.Thmtheorem6)

## Motivation

The slice asks for unbounded divisibility lengths in a fixed arithmetic
progression of indices in the ordinary Fibonacci sequence.

## Gap

The congruence used in the proof of Theorem 1.27(4)(b) concerns the same
family $F_{2p}$. The step-five sum requires cancellation by the fifth
power of the Fibonacci matrix minus the identity.
[Theorem 1.27 proof](https://arxiv.org/html/2611.32519v1#S3.p60.1)

## Route

For prime $p\equiv17,23\pmod{30}$, set $n=F_{2p}$ and
$Q=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$.
The matrix $Q^{2p}$ is scalar modulo $n$, with determinant one. Its
square is the identity. Strong divisibility of Fibonacci numbers forces
every return exponent to be a multiple of $2p$, and the scalar
$F_{2p-1}$ is strictly between 1 and $n$. The matrix order is $4p$.

The Fibonacci apparition congruences give $F_{p+1}\equiv0$ and
$F_p\equiv-1\pmod p$. The addition identity gives
$F_{2p}\equiv-1\pmod p$. The period modulo 4 gives
$F_{2p}\equiv3\pmod4$, so $4p\mid n+1$.
The same congruence appears in the proof of Flynn–Connolly's
Theorem 2 for odd primes $p\equiv2\pmod3$ and $p\equiv\pm2\pmod5$.
[Flynn–Connolly, pp. 6–7](https://math.colgate.edu/~integers/z87/z87.pdf)

Put $A=Q^5$. The determinant of $A-I$ is $-11$. The period
modulo 11 gives $n\equiv3$ or $8\pmod{11}$, so $A-I$ is
invertible modulo $n$. From $A^{n+1}=I$ it follows that
$\sum_{i=0}^n A^i=0$ modulo $n$, and the off-diagonal entry supplies
divisibility. Dirichlet's theorem in the class $17\bmod30$ makes
the family unbounded.

## Falsifier

A uniform upper bound on odd divisibility lengths contradicts the
unboundedness theorem. An eligible prime for which $F_{2p}$ is even
or fails the divisibility condition contradicts the prime-family theorem.

## Evidence

The declaration D5/S3/Arith/Recurrence/MandalMohanStepFive.prime_family
proves that for every prime $p$ in either class $17$ or $23$ modulo $30$,
$n=F_{2p}$ is odd and divides $\sum_{i=1}^n F_{5i}$.
The declaration D5/S3/Arith/Recurrence/MandalMohanStepFive.result gives
such a length $n>\max(B,1)$ for every natural bound $B$. A finite set
of solution lengths would have an upper bound, so the set is infinite.
The Lean sum starts at index zero with summand $F_{5(i+1)}$.

## Triage

- **Admission.** The tier-one slice was preregistered in [issue #39614](https://github.com/the-omega-institute/trureturing/issues/39614).

### What the settlement shows

- **Proved.** The public theorems in Evidence establish an unbounded family
  for offset zero and step five. The congruence $4p∣(F_{2p}+1)$
  closes the matrix power and the unit determinant permits geometric-sum
  cancellation. Each of the two prime classes gives valid lengths.
- **Open in this settlement.** Remark 1.6 still asks about the other
  offsets and steps. Conjecture 1.9 separately asks about sums of squares.

## ASSUMED-UNVERIFIED

Literature completeness beyond the sources inspected for issue #39614 is
ASSUMED-UNVERIFIED.
