---
slug: oeis-a092687-root-limit
bibkey: hanna2004a092687
doi: null
url: https://github.com/oeis/oeisdata/blob/72c53dd50967ac7166f7d31bf79be95174ec5bc6/seq/A092/A092687.seq
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Asymptotic/HannaA092687.result
---

# The root limit of OEIS A092687

## Problem

Václav Kotěšovec's conjecture in the `%C` line of OEIS A092687 revision 18 reads “Conjecture: Limit n->infinity a(n)^(1/n) = 3.” The offset is `0,2`. The initial term is 1, and the `%F` line gives Hanna's recurrence. [Pinned source](https://github.com/oeis/oeisdata/blob/72c53dd50967ac7166f7d31bf79be95174ec5bc6/seq/A092/A092687.seq#L5-L20)

| Source clause | Lean counterpart |
| --- | --- |
| The offset and initial term | `sequence 0 = 1`. |
| Every positive natural index | `sequence` sums over `Finset.range (n / 2 + 1)`. Each term is `(n - k).choose k * 2 ^ (n - 2 * k) * sequence k`. |
| The limit of the nth root is 3 | `result` uses natural `Filter.atTop`, the real power with exponent `1 / (n : ℝ)`, and the real neighborhood filter at 3. |

## Motivation

The limit measures the exponential growth of the common endpoint of the rows of A092686. For each positive $n$, the direct recurrence indices are $0\le k\le \lfloor n/2\rfloor$.

## Gap

The literature screen found no publicly replayable proof. Two public catalog proposals state the exact problem. The earlier proposal reports a checked proof using the same bounds $3^n/(n+1)\le a_n\le 3^n$ and says the proof has been withheld. Both public Lean files contain placeholders and give no proof to replay. The proof report predates this formalization. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/35727) · [Prior proof report #42681](https://github.com/lefttosolve2/open-math-agents/pull/42681) · [Second catalog proposal #58796](https://github.com/lefttosolve2/open-math-agents/pull/58796)

## Route

Let the start index of row $n$ be $n(n+1)/2$. In the flattened convolution its start is $n(n+3)/2$, the index of the final entry of original row $n$. The first convolution entry therefore gives $T(n,n)=T(n,0)$. The next $n+1$ entries give $T(n+1,k)=2T(n,k)+T(n,k+1)$ for $0\le k\le n$, extending each row by zero beyond its end. Expanding the recurrence from $(n,0)$ toward the diagonal uses $k$ steps that increase the column and $n-2k$ steps that keep it fixed. Their number is $\binom{n-k}{k}$, and each fixed-column step contributes a factor of 2. All intermediate steps stay above the diagonal because each step reduces the positive row-column gap by one or two, and the decrements sum to $n$. This gives the `%F` recurrence and its preceding indices uniquely determine the sequence.

Replace each $a_k$ in the recurrence by $3^k$ to obtain $S_n$. Splitting the weighted compositions into first parts of size one or two gives $S_{n+2}=2S_{n+1}+3S_n$, with $S_0=1$ and $S_1=2$. Two-step induction gives $(2/3)3^n\le S_n\le3^n$. Strong induction gives $a_n\le S_n\le3^n$. For $n\ge2$ every index in the sum satisfies $2(k+1)\le n+2$, so the inductive lower bounds give
\[
a_n\ge \frac{2S_n}{n+2}\ge \frac{4\cdot3^n}{3(n+2)}\ge \frac{3^n}{n+1}.
\]
The case $n=0$ follows from the initial term and $n=1$ gives $a_1=2$. The lower bound with denominator $3n+1$ lets the root squeeze use the existing degree-root limit of A192205.

## Falsifier

A positive real distance from 3 attained at unbounded positive indices by the exact roots would refute the claim.

## Evidence

The frozen declaration `D5/S1/Recurrence/Asymptotic/HannaA092687.result` proves the full real limit for the recurrence in the source. Its proof uses the exact natural estimates and the existing degree-root convergence theorem. The row expansion above is a mathematical derivation of the recurrence used by the Lean proof. [Lean source](../D5/S1/Recurrence/Asymptotic/HannaA092687.lean) · [Blueprint](../Blueprint/D5/S1/Recurrence/Asymptotic/HannaA092687.md)

## Triage

**Proved.** The comparison with the weighted transform yields uniform exponential bounds up to the factor $n+1$ and resolves the full root growth rate.

**Open here.** The leading asymptotic factor of $a_n/3^n$ remains undetermined.

## ASSUMED-UNVERIFIED

The literature screen is bounded and the proof reported in #42681 is unavailable for comparison or replay. Priority for the proof and independent invention remain unverified. [Earlier proof report #42681](https://github.com/lefttosolve2/open-math-agents/pull/42681)
