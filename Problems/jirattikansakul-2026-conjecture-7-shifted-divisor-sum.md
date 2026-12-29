---
slug: jirattikansakul-2026-conjecture-7-shifted-divisor-sum
bibkey: jirattikansakul2026congruences
doi: 10.5281/zenodo.25538108
url: https://arxiv.org/abs/2604.25394v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount
---

# Jirattikansakul et al., shifted divisor congruence at 16n+6

## Problem

Conjecture 7 of the versioned preprint and Conjecture 1 on printed page 12 of the journal article state the same proposition. Let $N=16n+6$ for some nonnegative integer $n$. Then

$$
\sum_{1\le k<\sqrt N}\sigma_0(N-k^2)\equiv 0\pmod4,
$$

where $\sigma_0(m)$ counts the positive divisors of $m$. [Preprint, Conjecture 7](https://arxiv.org/html/2604.25394v1#Thmtheorem7) · [Integers 26 (2026), A145, Conjecture 1](https://doi.org/10.5281/zenodo.25538108)

The Lean declaration `conjecture_seven` takes `n : ℕ`, including zero, and sets `N := 16 * n + 6`. For natural `k`, the paper's restriction is equivalent to `0 < k ∧ k ^ 2 < N`. Since `k ≤ k ^ 2` on these indices, the filter on `range N` loses none. Each positive residual contributes `(N - k ^ 2).divisors.card`. The natural sum has remainder zero modulo four. [Lean theorem](../D5/S3/Combinatorics/TwoColorPartition/JirattikansakulConjectureSeven.lean) · [Library source](../Library/RecurrenceAlgebraic/jirattikansakul2026congruences.md)

## Motivation

The journal's Theorem 1 proves the shifted divisor congruence on five progressions, including $16n+14$. The named conjecture is the complementary residue class within $N\equiv6\pmod8$. The frozen `OmegaZagierCount` module supplies the involution argument for the parity comparison. [Integers 26 (2026), A145, Theorem 1 and §7](https://doi.org/10.5281/zenodo.25538108)

## Gap

The paper leaves the named progression as a conjecture. The proof bridges the divisor counts and the Zagier fixed-point counts. Seven ordinary export aliases in the owner expose `orderCard`, `poolParity`, and their supporting definitions and lemmas through `ShiftedDivisorBridge`. [Owner](../D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.lean)

## Route

For $N\equiv6\pmod8$, write $A$ for the number of positive odd triples $(a,d,k)$ with $a<d$ and $ad+k^2=N$. Write $C$ for the number of positive pairs $(b,z)$ with $b$ odd and $2b^2+4z^2=N$. Pair the divisors of each odd-shift residual, which is 5 modulo eight and hence nonsquare. For each even shift $k=2z$, write the residual as $2u$ with $u$ positive and odd. Its divisor count is $2\sigma_0(u)$, and only square $u=b^2$ contributes modulo four.

```text
odd shifts  --> strict factor pairs --> exact contribution 2A
                       |
                       v
                x = y fixed points of Zagier on (b,x,y,z)
                       |
                       v  parity equals the cardinality of the whole pool
                pool b^2 + x^2 + 4yz = N
                       |
                       v  swap y and z, then swap b and x on y = z
                b = x and y = z fixed points
                       ^
                       |
even shifts --> square half-residuals --> contribution 2C modulo 4

A and C have the same parity --> 2A + 2C = 0 modulo 4 --> N = 16n + 6
```

The odd-side bijection sends $(a,d,k)$ to $(k,a,a,(d-a)/4)$. The even-side bijection sends $k=2z$ with $u=b^2$ to $(b,b,z,z)$, with inverse $2z$. The involutions preserve the indicated sets and their nonfixed orbits have size two. The final cancellation uses the cardinality equality proved by the even-side bijection `squareShiftsCard`. This equality is the live escape witness for `proof_shape = content`. [Proof](../D5/S3/Combinatorics/TwoColorPartition/JirattikansakulConjectureSeven.lean)

## Falsifier

A nonnegative $n$ with a nonzero remainder modulo four for the stated sum would refute the proposition. At $n=0$, the indices are 1 and 2, the residuals are 5 and 2, and the sum is 4.

## Evidence

The first successful scoped Lean build completed on 2026-12-28 UTC. The theorem source has SHA-256 `e25a36d3ff4c878139843c28b6b16c577e26e25ced2f63df6bdd501fdfb4ffda`. The compiled statement ID is `sha256:840e82eb468f2012b16f8c2c6d6054ace51cd4a56fff639bd04c6ab7ec501a17` and the type address is `sha256:54e5a4c517126d429b2b4daa9bd34fe50fd32e1eb46ef36e8cb31c61004c1729`. The axiom closure is `Classical.choice`, `Quot.sound`, and `propext`. The module pin is `sha256:b909d83171434358aa037a43589fc4453a9d4bc13918ea827bd40da5ebd6838e` and covers 21 declarations, comprising the public theorem and 20 private declarations used by its proof. [Frozen inventory](../Golden/Frozen/state/D5/S3/Combinatorics/TwoColorPartition/JirattikansakulConjectureSeven.lean.json)

Against baseline `82059f410e6210774db0625fb7015278c3a38082`, the owner retains its 57 declaration identities and pin `sha256:5b5099e50de9854235f1bedb55f9c4fe99c1c4ade1ba74af104d2029e45a27a5`. Its current source SHA-256 is `ee01cca3f7db23df3798889239900afc45ad2eba1c22f2368e8a11acc35acc92`. The first seven directly used frozen declarations below belong to `OmegaZagierCount` in the private `LimitingEight.Zagier` namespace. The last two belong to `OmegaOddModFour.TwoColorCount` in the same directory. `Triple` occurs in compiled helper types. The proof also uses the unfrozen `DeWittKeith.two_mul_card_factorPair`. [Owner inventory](../Golden/Frozen/state/D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.lean.json) · [Odd-square and carrier inventory](../Golden/Frozen/state/D5/S3/Combinatorics/TwoColorPartition/OmegaOddModFour.lean.json)

| Declaration | Frozen statement ID |
|---|---|
| `ordered` | `sha256:676066dabf2a30dc301034c3270cce523b4790ec5f43aa5a131e9eebf26d0f2e` |
| `memSol` | `sha256:6f1c27363d4dc36492fde9c4b35a40e0fc1e045aff351304cacc4529a65d91cb` |
| `orderCard` | `sha256:381cd61a4ddad6ea1def6fc336f4e0299fec382d84710905c5c6b9496950d6fb` |
| `poolParity` | `sha256:dac67e45aa9c5d98278fbc8f1741cc7963841cd7b0e1985a32e43bbc09eea7f7` |
| `fixedC` | `sha256:b9126196d838c5b3bc09f6218271e79671d168b80ff7b7fac428c31077529a4d` |
| `memC` | `sha256:522bdf1cd8722f54b0f173ae734daafccdd27f02b46c902e138e0d13b8be3480` |
| `fixedParity` | `sha256:9d5d7a41dd1a4ef2ac84d11bfe1cc3ffb856537b1610ecb97a8277be01e3654d` |
| `oddSq8` | `sha256:e807f0e2cdac81251bf375b6be256627944bafe77a9a0243804c7482eaa4242f` |
| `Triple` | `sha256:08957baa3cdc547e5580b34330b773250ec3c6dda1caee746b855da08174f836` |

The same-owner Reg mirror compiles and selects the full natural sum before the remainder. Its source SHA-256 is `c9c7e3fb6511f38f28227396c7d71a4aa2987e969b2544df1068bf3da48e76cc`. The scoped report records `declared_unresolved` for the source-equivalence binding. `IE-C050 ClosedTruthReadout` reports `source.unsafe_or_external` at `Nat.decLt`, and the binding certificate is missing. The unfinished registration is tracked under CLAUDE §3.9. [Reg mirror](../Reg/D5/S3/Combinatorics/TwoColorPartition/JirattikansakulConjectureSeven.lean) · [#47814](https://github.com/the-omega-institute/trureturing/issues/47814)

## Triage

The typed Scribe `Proved` claim binds the public theorem to the exact Tier 1 external conjecture under `admission_basis = open-problem-resolution`. The same proof establishes sufficiency for $N=8n+6$ through the private helper `shiftedDivisorSum_mod_four`. The authors' further conjecture concerns necessity for arbitrary progressions $An+B$. Its probe ended unresolved. [#47789](https://github.com/the-omega-institute/trureturing/issues/47789) · [#47793 outcome](https://github.com/the-omega-institute/trureturing/issues/47793#issuecomment-8149876921)

## ASSUMED-UNVERIFIED

The versioned preprint and journal article establish the attribution, statement, and numbering. The preregistration's bounded literature and repository search found no earlier settlement. Global priority remains unverified. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/47789)
