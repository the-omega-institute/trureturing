---
bibkey: ghoshtiwaribanerjee2026squeezedphotocurrent
authors: Debopriyo Ghosh, Devvrat Tiwari, and Subhashish Banerjee
year: 2026
title: "How squeezing shapes the relations between heat, spin, and photocurrents in open quantum systems"
doi: 10.48550/arXiv.2612.15480
url: https://arxiv.org/abs/2612.15480v1
claim: "A photodetection unraveling of the squeezed thermal qubit uses Bogoliubov jumps. The paper derives the relation between the mean photocurrent and energy current."
strata_touched: []
license: citation-only
triage: anchor
---

# Variance of qubit heat estimates from jump records

Equation (29) specifies the two Bogoliubov jump operators. Equations
(40) and (41) relate the detected current to spin and energy in the
paper's model. The estimate below targets the dissipative change of
the bare Hamiltonian with gap $\omega>0$. The score has finite second
moments and the variance rate is the leading infinitesimal variance
per unit time. [Source, Section III.1.1](https://arxiv.org/html/2612.15480v1)

Let $A,B>0$ be the emission and absorption rates at the two energy
eigenstates. The normalized jump-mode vectors have absolute overlap
$c$. An arbitrary mode POVM with real scores gives a first-moment
operator $W$. Its second-moment operator dominates $W^2$, and a
projective readout of $W$ attains equality. With zero score for no
click and $c<1$, the exact minimum of the worst-case variance rate is
\[
\min_{x\in\mathbb{R}}\max\left\{
 A\bigl(\omega^2+(u+x)^2\bigr),
 B\bigl(\omega^2+(u-x)^2\bigr)
\right\},
\qquad u=\frac{\omega c}{\sqrt{1-c^2}}.
\]
The two terms are the two energy-eigenstate variance rates. Collinear
active modes preclude an all-state unbiased score with this zero
no-click convention.

Allowing a deterministic increment $\kappa\,dt$ gives the optimum
\[
\frac{\omega^2(A+B)^2}{
 \displaystyle\min_{0<q<1}
 \frac{(A-B)^2+AB(1-c^2)/(q(1-q))}{qA+(1-q)B}
}.
\]
At the minimizing mixture of the two mode states, a Sylvester
equation gives a score with equal endpoint variance rates. For
collinear active modes with different rates, a constant click
score and a deterministic increment attain the optimal finite
variance rate. An unbiased estimate with the increment requires
the two rates to differ in the collinear case.

For positive squeezing $r$, let $N$ be the thermal occupation and
$A_0,B_0$ the two rates at $N=0$. The zero-increment optimum grows as
$1/N$. With unrestricted compensation it converges to
$A_0\omega^2\cosh^2(2r)$. A constraint $|\kappa|\leq k$ preserves the
$1/N$ growth for $k<2\omega/(1/B_0-1/A_0)$ and permits bounded
variance at and above that threshold. These conclusions use the
bare energy gap, the specified dissipator and physical elapsed time.

The general constrained quantum-estimation framework is due to
Gessner and Smerzi. The proof and formalization request record the
two-mode optimum and squeezed-bath limits. [Estimation framework](https://arxiv.org/abs/2303.06108v2) · [Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1957)
