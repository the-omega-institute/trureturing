---
slug: gacitua-kiwi-pavez-2026-graphon-connectivity-hitting-time
bibkey: gacituakiwipavez2026graphonhittingtimes
doi: 10.48550/arXiv.2611.33540
url: https://arxiv.org/abs/2611.33540v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Graphon/HittingWindow
  - D5/S3/Combinatorics/Graph/Graphon/PriorityProcess
---

# Gacitúa Fuentes, Kiwi and Pavez-Signé's graphon connectivity hitting time

## Problem

Conjecture 5.1 considers each fixed connected, Lebesgue-measurable symmetric graphon $W\colon[0,1]^2\to[0,1]$ for which $g_W(t)/t\to0$ as $t\downarrow0$. Here $g_W(t)=\lambda\{x:\int_0^1 W(x,y)\,dy\le t\}$. For every fixed integer $K\ge2$, the probability that the vertex-$K$-connectivity and minimum-degree-$K$ hitting indices agree tends to one as the number of vertices tends to infinity. [Author statement, §5, p. 29](https://arxiv.org/pdf/2611.33540v1#page=29)

Connectedness means that every measurable cut with both sides of positive Lebesgue measure has positive cross integral. The law first samples independent uniform types on the unit interval and, conditional on them, includes each distinct unordered pair independently with probability given by the graphon. Conditional on the host, all orders of its realized edges are equally likely. The two times are the minimum prefix indices with minimum degree at least K and with vertex K-connectivity, respectively. Vertex K-connectivity requires more than K vertices and connectedness after deletion of every set of at most K−1 vertices. The proof gives a common finite first hit with probability tending to one.

## Motivation

A random graphon host is sampled using independent uniform vertex types and conditionally independent edge indicators. Given the host, its edges are revealed in uniform random order. The conjecture asks for agreement along this one process. Final-graph $K$-connectivity does not specify its first occurrence under the conditional ordering. [Author process, §1, pp. 4–5](https://arxiv.org/pdf/2611.33540v1#page=4)

## Gap

Final-graph connectivity does not determine the first prefix meeting the connectivity condition. The two hitting times must be compared in the same ordered host.

## Route

Use independent continuous priorities on unordered pairs. A type-measurable early threshold and a deterministic late threshold produce two prefixes of the same host order. At the early prefix, removing any set of at most $K-1$ vertices leaves a connected component containing every survivor that was outside the early low-degree set. No new edge with both endpoints in the early low-degree set arrives between the selected early threshold and the degree hit. Consequently the minimum-degree condition at the hit attaches every remaining survivor to the connected component. Bounds for small, intermediate and macroscopic connected sides justify this argument simultaneously for all deletion sets.

## Falsifier

A positive-measure cut omitted from the connectedness reduction, an early cut using edge marks, or failure of the simultaneous deletion bound invalidates this proof route.

## Evidence

The issue preserves the Tier 3 scope, the conditional-order prediction, the prospective falsifier, and the bounded prior-art screen. Its acceptance criteria cover the concrete sample law, the deletion argument and all three cut scales. The target is the original Conjecture 5.1. [Original preregistration #43851](https://github.com/the-omega-institute/trureturing/issues/43851)

The exact endpoint has a validated primary Reg binding. The remaining 180 supporting theorem registrations and their missing evidence are tracked in the support issue. [Supporting escape registrations #43880](https://github.com/the-omega-institute/trureturing/issues/43880)

## Triage

The proof route establishes a common finite hit with probability tending to one. The proof uses a single jointly sampled process and gives a deletion argument uniform over all sets of size at most $K-1$ for each fixed $K$. A sequence of growing connectivity thresholds and the Hamiltonicity assertion of Conjecture 5.2 are outside this result. [Author questions, §5](https://arxiv.org/html/2611.33540v1#S5)

## ASSUMED-UNVERIFIED

The cited literature search was bounded. Priority relative to work beyond the cited screen remains unverified.
