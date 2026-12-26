---
bibkey: chendotysoloveichik2014deterministic
authors: Ho-Lin Chen; David Doty; David Soloveichik
year: 2014
title: "Deterministic function computation with chemical reaction networks"
doi: 10.1007/s11047-013-9393-6
url: https://arxiv.org/abs/1204.4176
claim: "A function between powers of the natural numbers is deterministically computed by a chemical reaction network if and only if its graph is semilinear."
strata_touched:
  - D5/S0/Computability/GuardedRules/ComputedFunctions
license: citation-only
triage: anchor
---

# Functions computed by reaction networks under every schedule

A reaction consumes one finite multiset of molecules and produces another, so it
is a guarded rule on a vector of counters. The abstract states that a function
$f:\mathbb N^k\to\mathbb N^l$ is computed with a guaranteed correct answer, for
every order of the reactions, if and only if the set
$\{(x,y)\mid f(x)=y\}$ is semilinear.

The source is cited for this notion of computation and for the size of the class
without a commutation hypothesis. Its networks may keep reacting after the
output has settled, while the programs compared with it here are required to
halt. It is not cited for the class computed by pairwise commuting rules.

## Verified locator

- DOI: https://doi.org/10.1007/s11047-013-9393-6
- Preprint: https://arxiv.org/abs/1204.4176
- *Natural Computing* 13, pp. 517–534.
