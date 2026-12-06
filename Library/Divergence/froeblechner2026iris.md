---
bibkey: "froeblechner2026iris"
authors: "Markus B. Fröb and Gandalf Lechner"
year: 2026
title: "IRIS: State distinguishability on von Neumann algebras and axiomatic characterisations of relative entropy"
doi: "10.48550/arXiv.2612.05431"
url: "https://arxiv.org/abs/2612.05431v1"
claim: "Definition 2.4 and Theorem 2.5 describe support curves by slope measures. Lemma 3.4 and Theorem 3.7 identify the operational curve and give data processing."
strata_touched:
  - D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported
license: "citation-only"
triage: "anchor"
---

# Intrinsic relative information and finite testing records

The paper represents a pair of normal states by the attainable outcomes of binary tests. Its support curve in the relevant orientation is the positive-part mass of the first state minus a positive multiple of the reference state. The slope measure records the change in slope, and the relative-entropy representation integrates the support curve. [Primary source, Sections 2–4](https://arxiv.org/pdf/2612.05431v1)

## Sharp loss interval from two finite records

Take normalized finite input states satisfying \(a\sigma\leq\rho\leq b\sigma\) for \(0<a<1<b\), and measure the optimal testing values of the input and output pairs on the same grid of \(N\) cells. Write \(H\) and \(K\) for their full testing curves. They are call functions of mean-one slope laws on \([a,b]\), and \(K\leq H\) is the convex-order condition for a martingale from the output law to the input law. The relative-entropy loss is the integral of \((H-K)/t\).

Let \(S_K\) be the chord spline of the recorded output values. Replacing \((H,K)\) by \((\max(H,S_K),S_K)\) preserves both records and decreases the pointwise gap. The output slope law is then fixed at the grid knots. Conditional Jensen replaces each input cell in each martingale row by its mean. Minimizing the sum of the resulting relative-entropy perspectives gives the sharp lower endpoint. The upper endpoint uses the input chord spline and minimizes output entropy by averaging within cells. Finite classical channels attain both bounds, using at most \(N(N+1)\) input symbols and \(N+1\) output symbols for the lower endpoint and \(N+1\) input symbols and \(N\) output symbols for the upper endpoint.

For knots \((1/2,1,3/2)\) and central input and output values \(1/5\) and \(1/20\), the sharp interval is approximately \([0.056697902,0.099646847]\) nats. The exact lower bound is strictly greater than the lower bound from separate entropy optimizations. The result allows arbitrary finite dimensions and channels. The observations are exact optimal testing values. Converting the entropy loss into a thermodynamic cost requires specifying the implementation. [Derivation and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1618#issuecomment-7457070710)
