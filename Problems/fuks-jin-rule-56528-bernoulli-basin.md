---
slug: fuks-jin-rule-56528-bernoulli-basin
bibkey: fuksjin2020numberconserving
doi: 10.1142/S0129183120501727
url: https://arxiv.org/abs/2601.00479v1
triage: theorem
motivation_gids:
  - D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528.result
---

# The Bernoulli basin of the Rule 56528 local-structure recurrence

## Problem

Let \(p\in[0,1]\) and \(q=1-p\). Start the Rule 56528 local-structure recurrence at \((q^2,q^3,pq^2)\). The update is Eq. (17) with the four overlapping block products and the zero-denominator rule of Eq. (18). For \(0<p<1\), show that \(q-x_n\) and \(x_n-1+2p\) stay positive for every \(n\), so the rational Eq. (19) agrees with the overlap update along the orbit. Show that the triple converges to \((q-pq^2,q-2pq^2,pq^4)\), Eq. (20), for every \(p\in[0,1]\). The endpoint inputs use Eqs. (17)–(18). This is the basin step of Proposition 5.1 in the arXiv v1 HTML, numbered Proposition 4 on printed page 14 of the v1 PDF. [Source §5](https://arxiv.org/html/2601.00479v1#S5) · [PDF](https://arxiv.org/pdf/2601.00479v1#page=14)

## Motivation

Local stability controls a neighborhood of the fixed point. Convergence from Bernoulli data requires knowing that the prescribed starting triple reaches its basin for every interior density, with no singular Eq. (19) iterate. This establishes the stated prediction of the local-structure model over the full density interval.

## Gap

The proof after Eq. (22) gives local stability and leaves basin membership to a numerical illustration at \(p=0.3\) in Figure 4. The specific missing argument is basin membership for the Bernoulli family. The source states the conclusion as a proposition. The corresponding formal settlement supplies the missing all-real argument and explicit divisor bounds. [Proposition and proof](https://arxiv.org/html/2601.00479v1#S5) · [Literature note](../Library/Recurrence/fuksjin2020numberconserving.md)

The exact-identifier search in the main and theory-source repositories used revisions `58ef3c7bba834ebbe82fef361962342be169b9cb` and `7aa0a1f` as recorded in the preregistration. It found no exact duplicate. The registered citation check found no such proof in the accessible citing article or the book correction. The novelty claim is bounded to the argument missing in arXiv v1 and the cited search scope. [Registration #40399](https://github.com/the-omega-institute/trureturing/issues/40399)

## Route

For \(0<p<1\), set \(r=q^2\), \(A=(q-x)/p\), \(W=(q-x-z)/p\), \(u=A-r\), \(d=W-r(1-A)\) and \(E=(1-r)u+d\) on the plane \(x-y=pr\). The Bernoulli triple starts in the triangle \(u,d\geq0\), \(E\leq E_0=p^2q(2+q)\). There \(r\leq A\leq M=2q/(1+q)<1\) and \(r(1-A)\leq W\leq1-A\). Thus \(q-x\geq pq^2\) and \(x-1+2p\geq p^2/(1+q)\).

Writing \(s=W/A\), the step has \(u'=(u^2+rd)/A\) and \(E'=E-T\) with \(T=ru s^2/(1-A)\). The bound \(d'\geq[(1-r/A)^2+r^2/A]d+ru^2/A^2\) closes the triangle. The lower bounds \(T\geq r^3(1-M)u/M^2\) and \(u'\geq(r/M)d\) yield \(E_{n+2}\leq(1-\eta)E_n\), where \(\eta=r^4(1-M)/M^3\in(0,1)\) for each fixed interior density. It follows that \(0\leq E_n\leq(1-\eta)^{\lfloor n/2\rfloor}E_0\), so the coordinates tend to Eq. (20). At each endpoint the four overlap denominators vanish and \(pq^4=0\). Eqs. (17)–(18) give the constant triples \((1,1,0)\) and \((0,0,0)\).

## Falsifier

An exact interior state in the stated plane and triangle that violates invariance, either divisor bound, equality of the overlap and rational updates, or the registered two-step estimate would refute the corresponding claim. An endpoint update that changes its designated starting triple under the four zero-denominator branches would refute the endpoint statement.

## Evidence

The frozen result is `D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528.result`, declaration ID `sha256:663f3726acef4656c3f6923a028fba8543e2ac054acb071634f763deba84e0e2`. Its supporting statements are `triangle_step`, declaration ID `sha256:84fb4f858c1f2a7784c78df09aebd05d810fbe788825343de9773e4209e14061`, and `endpoint_orbits`, declaration ID `sha256:6075fcf00530ca991f00173e3ae4fb80e24556f3343654027ab84e7f576d7cf4`. [Lean module](../D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528.lean)

The hand argument preceded registration. Issue #40399 fixed the independent finite test at 14:43:51 UTC on 2026-12-05, before the independent run at 14:50:38 UTC. Two exact rational transcriptions agreed on two updates from 495 mesh states and 11 Bernoulli starts at 11 densities. The 506 two-step bounds passed, including 495 strict positive-energy slacks and the expected 88 one-step stalls. The two raw endpoint checks found singular quotients, and the four overlap updates fixed both endpoint inputs. This is finite prospective evidence for the stated test. The all-real conclusion follows from the invariant triangle proof. [Test specification](https://github.com/the-omega-institute/trureturing/issues/40399)

## Triage

- Proved in Lean by `result`. The overlap orbit from the Bernoulli start converges to Eq. (20) over the closed interval. Every interior iterate lies in the triangle, satisfies both divisor bounds, and advances by Eq. (19).
- Proved in Lean by `triangle_step`. The plane and triangle are invariant, the two divisor bounds hold throughout the triangle, and two steps contract the energy.
- Proved in Lean by `endpoint_orbits`. Each endpoint overlap orbit is constant and the individual overlap terms use the zero rule.

## ASSUMED-UNVERIFIED

The citing chapters were available only as references or previews, one OpenAlex citing record could not be retrieved, and the publisher text was unavailable. Source fidelity is tied to arXiv v1. Attraction outside the proved triangle, a rate uniform up to the endpoints, and asymptotics of the full cellular-automaton evolution lie outside the settlement. [Literature scope](https://github.com/the-omega-institute/trureturing/issues/40399)
