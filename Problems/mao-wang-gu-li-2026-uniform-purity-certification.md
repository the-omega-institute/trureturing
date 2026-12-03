---
slug: mao-wang-gu-li-2026-uniform-purity-certification
bibkey: maowangguli2026uniformcertification
doi: 10.1088/0256-307X/43/7/070601
url: https://arxiv.org/abs/2508.09259v2
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Measurement/UniformCertification/Refutation.result
---

# Purity-promised uniform certification

## Problem

Mao, Wang, Gu, and Li, arXiv:2508.09259v2, supplementary PDF p. 10:

> Conjecture 2. If a state can be uniformly certified under the condition that the state is pure, the condition can be removed.

Definition 1 (PDF p. 2) applies one common $2\times2$ unitary at every
qubit, then measures the labelled computational basis. The general
operational claim quantified here is that for every $N>0$, every unit
complex amplitude $v$ on $\{0,1\}^N$, and every
$0<\epsilon<1/(64N^2)$, existence of a finite independent-copy uniform
measurement certifier under a purity promise implies existence of a
certifier without that promise at the same cutoffs. Completeness is
acceptance with probability at least $2/3$ for every valid promised
state of fidelity $F>1-\epsilon$. Soundness is rejection with
probability at least $2/3$ when $F<1-8N\sqrt\epsilon$.
All finite adaptive deterministic policies and measurable classical
randomizations are allowed. The fidelity is $\operatorname{tr}(vv^*\rho)$.
The two cutoffs are from Theorem 1 of the source. Conjecture 2 itself
does not prescribe a sample-complexity rate.

## Motivation

Chen et al., [arXiv:1212.3503v2, p. 6](https://arxiv.org/pdf/1212.3503v2),
give a pure/mixed uniqueness separation for a qutrit and a different
measurement model. Connelly–Whiteley's [rigidity result](https://doi.org/10.1137/S0895480192229236)
motivates the nine cross-distances used here. The general uniform
measurement implication is the target. The graph-state-specific
question and stabilizer-only Conjecture 1 remain outside the result.

## Gap

[Issue #37233](https://github.com/the-omega-institute/trureturing/issues/37233)
records the preregistered source and witness. Its literature search found
no direct resolution in the checked scope.

## Route

Take the five products of unnormalized singlets on six sites
$12|34|56$, $12|36|45$, $14|23|56$, $16|23|45$, $16|25|34$, as columns of $V$.
Set $x=(3,-4,-3,-8,-5)^T$ and
$P=Vxx^TV^*/596$, $\rho=VQV^*/596$, with the rows of $Q$ given by

```text
15  -9  -6 -19 -12
-9  16   8  27  16
-6   8   9  19  14
-19 27  19  54  35
-12 16  14  35  25
```

The five positive LDL pivots are $15,53/5,253/53,1438/759,1407/1438$.
Both diagonals coincide, both traces are one, and the exact fidelity
is $19798/22201<9/10$. Every common unitary acts on $V$ by the cube of
its determinant and therefore preserves these laws.

A pure complex competitor with matching computational and Hadamard
probabilities has weight-three support in both bases. A finite rational
reconstruction identity expresses its twenty allowed coordinates as
the five singlet columns using five selected computational coordinates
and fifteen excluded Walsh coordinates. Nine squared moduli then give
the cross-distances between $\{0,a,d\}$ and $\{b,c,e\}$, which force
the five coefficient vector to equal a unit complex scalar times $x$.
This establishes equality of the projectors.

Compactness of the normalized six-qubit pure amplitudes gives a positive
gap in the two-setting outcome data at fidelity at most $19/20$.
Append $k$ zero qubits to both witnesses. Include the ancilla-zero
computational event and first-six marginals in both bases. If the
ancilla-zero probability is close to one, the normalized ancilla-zero
slice has fidelity at most $19/20$ whenever the padded pure competitor
has fidelity at most $9/10$. The dimension-independent bound on event
probability changes is $2\sqrt{2(1-F)}$. Thus one positive gap $d$
works for all padding sizes. Choose $N=6+k$ large enough that
$\epsilon=1/(6400N^2)$ gives $2\sqrt{2\epsilon}<d/4$.
The two linked promises have thresholds $1-\epsilon$ and $9/10$.
Independent empirical estimates of each of the 129 event coordinates
with error $d/4$ and a finite union bound yield success at least $2/3$.
Acceptance means every empirical coordinate differs from its target
value by less than $d/2$.

The padded mixed state has identical full uniform laws and fidelity
$19798/22201$. Every finite adaptive transcript has the same product
probability under the two states. Integrating deterministic acceptance
over any randomized policy gives identical acceptance probabilities,
contradicting the completeness and soundness requirements.

## Falsifier

A certifier satisfying both requirements for all density states at the
same fixed padded size and thresholds would have to assign two different
acceptance probabilities to identical transcript laws.

## Evidence

- `Refutation.six_qubit_exact` proves the full six-qubit exact
  identification and ambiguity statement.
- `CompactGap.compact_gap` takes the exact identification to a positive
  six-qubit gap. `ZeroPadding.padded_gap` carries it uniformly to the
  padded registers. `Refutation.result : ¬ claim` proves the operational
  refutation.
- The original source and antecedents are cited in
  `Library/ProcessReconstruction/maowangguli2026uniformcertification.md`.

## Triage

`theorem`. Supplementary Conjecture 2 makes a universal implication about
pure targets. A single target and a pair of linked cutoffs at a fixed size
suffice to refute it in the independent-copy uniform measurement model.

- **Proved mechanism.** On the five singlet columns every common
  single-qubit unitary acts by the same determinant phase. The
  computational diagonal thus determines the full uniform law for
  these two densities. The law's set of compatible projectors contains
  only the target, while its set of compatible density matrices also
  contains a positive semidefinite mixed state. Its exact fidelity is
  $19798/22201$. At the padded thresholds the target requires acceptance
  of at least $2/3$ and the mixed state allows at most $1/3$. Their
  acceptance probabilities agree for every finite adaptive policy and
  every measurable classical randomization.
- **Proved surviving statements.** The two bases identify the target
  under the purity promise, and the padded first-six marginals and
  ancilla-zero event enable finite-copy certification under that
  promise. For an unrestricted certifier to meet the linked thresholds,
  its allowed measurements must distinguish the target's law from
  those of all densities below the soundness cutoff. The proof supplies
  a finite copy count through the positive gap.
- **Adjacent claims.** Theorem 1 in the source gives an unrestricted
  guarantee for its odd open-chain graph-state protocol and
  remains applicable in that setting. The proposed even-length
  one-dimensional graph-state extension in the supplement invokes the
  stabilizer-promise implication in Conjecture 1. That implication and
  the graph-state-specific purity implication remain unresolved by
  this witness. The paper's suggested route from a proof of
  Conjecture 2 to confidence in Conjecture 1 is unavailable because the
  general purity implication is false. A uniform sample-complexity
  rate and certification with collective measurements or correlated
  input copies remain outside the proved statements.

## ASSUMED-UNVERIFIED

OpenAlex citing-work and Semantic Scholar endpoints were rate limited.
Citation coverage remains incomplete, so the search leaves priority
unverified.
