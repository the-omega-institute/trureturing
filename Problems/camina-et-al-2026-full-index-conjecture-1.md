---
slug: camina-et-al-2026-full-index-conjecture-1
bibkey: caminagroups2026fullindex
doi: 10.48550/arXiv.2612.02896
url: https://arxiv.org/abs/2612.02896v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.result
---

# Camina et al. Conjecture 1 on groups of full index

## Problem

Alan R. Camina, Rachel D. Camina, Mark L. Lewis, Iris Gilabert, and Jack Saunders state Conjecture 1 in *Groups of full index revisited*, arXiv:2612.02896v1, §4, p. 12. [Paper](https://arxiv.org/pdf/2612.02896v1#page=12) · [Issue #40676](https://github.com/the-omega-institute/trureturing/issues/40676)

> Suppose that G is a finite almost simple group. Then either G is full index or G is not simple and 2 is the only quasi-central prime for G.

| Source clause | Lean counterpart |
| --- | --- |
| Every finite almost simple group | `∀ (G : Type) [Group G] [Finite G], Camina.IsAlmostSimple G → …`. The premise gives an injective homomorphism to the automorphism group of a nonabelian simple group whose image contains its inner automorphisms. |
| Full index | `Camina.FullIndex G` equates `Camina.classSizeLcm G` with \(\lvert G\rvert\). The lcm ranges over `conjugatesOf x` for every \(x\in G\), where repeated representatives leave the lcm unchanged. |
| The second alternative requires nonsimplicity | The second disjunct of `Camina.claim` begins with `¬ IsSimpleGroup G`. |
| \(2\) is a quasi-central prime | `Camina.QuasiCentralPrime G 2` requires primality and divisibility of \(\lvert C_G(x)\rvert\) for every \(x\). The paper introduces the predicate for centre-free groups, and `candidate_center_eq_bot` supplies that domain condition for the witness. |
| \(2\) is the only such prime | The second disjunct also includes `∀ p, Camina.QuasiCentralPrime G p → p = 2`. |

## Motivation

The paper states a full-index dichotomy in Theorem 2 for almost simple groups with socle \(\operatorname{PSL}_2(q)\), where the sole quasi-central prime in the exceptional case is \(2\). Conjecture 1 proposes a dichotomy for arbitrary finite almost simple groups. [Paper, §4](https://arxiv.org/pdf/2612.02896v1#page=12)

## Gap

The gap concerns groups with higher-rank socle and a field automorphism. The selected witness has socle \(\operatorname{PSL}_3(64)\) and a field factor of order \(3\). The bounded literature screen recorded with #40676 found no independent refutation in the sources searched. [Source discussion, pp. 12–13](https://arxiv.org/pdf/2612.02896v1#page=12) · [Literature screen](https://github.com/the-omega-institute/trureturing/issues/40676#issuecomment-7456564105)

## Route

Take \(G=\operatorname{PGL}_3(64)\rtimes\langle\sigma\rangle\) with \(\sigma(a)=a^4\) on \(\mathbf F_{64}\), acting entrywise. Conjugation on the embedded \(\operatorname{PSL}_3(64)\) is faithful and restricts to its inner automorphisms. The embedded subgroup is the least nontrivial normal subgroup. The group is centre-free and nonsimple.

Every element with nontrivial projection onto \(\langle\sigma\rangle\) has order divisible by \(3\). Its cyclic subgroup lies in its centralizer. For a projective element, choose a linear lift and split according to whether its characteristic cubic has a field root. The root case yields a \(1+2\) block decomposition with a projective centralizer element of order \(3\), or the regular unipotent class with a representative fixed by the field factor. In the irreducible case, the cubic extension supplies a projective centralizer subgroup of order \(4161\), divisible by \(3\). The common divisor rules out full index by the lcm–gcd identity and contradicts the uniqueness of \(2\).

The regular unipotent Jordan and Singer witnesses have centralizer orders \(12288\) and \(4161\). For the Singer witness, the projective exponent congruence excludes both nonidentity field cosets, and the linear calculation eliminates the scalar twist. The two orders have gcd \(3\), so the universal divisibility gives the exact invariants.

## Falsifier

Failure of the faithful action, a centralizer order indivisible by \(3\), or a discrepancy in the source clauses would defeat the corresponding step. The two exact centralizer sizes give a separate check of the gcd and uniqueness claims.

## Evidence

The settling declaration is `Camina.result : ¬ Camina.claim`, with `Camina.claim : Prop`. The Stage A report records that the compiled axiom closures are contained in \(\{\mathrm{propext},\mathrm{Classical.choice},\mathrm{Quot.sound}\}\). The `refutes` selector designates `result` for the §3.9 registration exception. Stage A reports `declared_validated` for `Camina.Counterexample.sigma_apply`, with continuation `.unknown`. The other 41 audit targets are open. [Lean source](../D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.lean) · [Blueprint](../Blueprint/D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.md) · [Literature note](../Library/Algebra/caminagroups2026fullindex.md) · [Stage A](https://github.com/the-omega-institute/trureturing/pull/40709) · [Audit #40707](https://github.com/the-omega-institute/trureturing/issues/40707)

## Triage

The dossier concerns the full universal statement of Conjecture 1 at theorem scope.

### What the settlement shows

- **Proved.** The order-three field extension supplies a counterexample with \(\lvert G\rvert=844215551262720\), \(\gcd_{x\in G}\lvert C_G(x)\rvert=3\), \(\operatorname{lc}(G)=\lvert G\rvert/3=281405183754240\), and quasi-central prime set \(\{3\}\). The two disjuncts fail because the common odd divisor obstructs full index and violates the restriction to \(2\). `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.candidate_counterexample` and `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.result`.
- **Theorem 2 in the source.** The proof relies on a claim of Lang–Steinberg surjectivity on the finite group \(H=\operatorname{PGL}_2(q)\). At \(g=1\), the field automorphism \(F\) fixes \(\operatorname{PGL}_2(\mathbf F_p)\) pointwise. The map \(h\mapsto h^{-1}F(h)\) sends that nontrivial subgroup to the identity, so it is noninjective and hence nonsurjective on \(H\). The degree-three refutation of Conjecture 1 uses independent centralizer calculations. [Paper, §4](https://arxiv.org/pdf/2612.02896v1#page=12)
- **Other source results.** The paper's full-index result for \(G\leq\operatorname{Inndiag}(S)\) retains its original scope. The earlier extension examples for §1, Questions (a) and (b), also have independent arguments. [Paper, §§1–2 and 4](https://arxiv.org/pdf/2612.02896v1#page=12)
- **Open here.** The general odd-prime family from #40676, and a classification of quasi-central primes for almost simple groups outside the paper's established cases, remain separate questions. [Issue #40676](https://github.com/the-omega-institute/trureturing/issues/40676)

## ASSUMED-UNVERIFIED

The literature search is bounded. Historical priority and completeness of the literature screen are unverified.
