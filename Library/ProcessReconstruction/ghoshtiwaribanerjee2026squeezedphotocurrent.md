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

## Net energy from jump timing and a finite retained record

Consider an undriven qubit prepared in one of its two energy
eigenstates with equal prior probabilities. Assume known duration,
known positive rates $A,B$, and ideal detection of every jump with
the mode unresolved. Each click flips the level. For squared-error
estimation of the net bare-energy change with gap $\omega$, the
minimum risk based on the total count is
\[
R_{\mathrm{count}}(t)
=\frac{2\omega^2 AB}{(A+B)^2}(1-e^{-(A+B)t}).
\]
An even count gives zero net energy. For each odd count, the
likelihood ratio of the two preparations is $A/B$.

With complete time stamps the end parity and the signed dwell time
suffice for this estimate. For fixed unequal positive rates let
$\lambda=\sqrt{AB}$ and $C=(A+B)/2-\lambda$. The full-record risk obeys
\[
R_{\mathrm{times}}(t)\sim
\frac{\omega^2\sqrt{\pi\lambda/2}}{|A-B|}\,
t^{-1/2}e^{-Ct}.
\]
The geometric mean of the path laws is the homogeneous
rate-$\lambda$ Poisson law times $e^{-Ct}$. Its odd-count signed
dwell time has the standard telegraph density. Integrating the
squared-error posterior variance against that density gives the
constant. Equal rates give equal path laws and equal risks.
[Telegraph density, Cinque–Orsingher](https://arxiv.org/abs/2010.02689v1) · [Bessel asymptotic](https://dlmf.nist.gov/10.40.E1)

Among encoders that can process all time stamps before choosing
the retained symbol, the optimal two-symbol risk tends to
\[
\frac{\omega^2}{2}\min\left\{\frac{A}{2A+B},\frac{B}{A+2B}\right\}.
\]
The source of this positive floor is the three-point limiting
energy law. A three-symbol encoder reports the nearest of
$-\omega,0,\omega$ to the posterior mean. Its squared error is
asymptotically optimal for that alphabet, and is
$2\sqrt{3}/\pi$ times the full-record optimum. The alphabet bound
allows processing and working storage before the final symbol
is retained. The comparison concerns finite-time net energy
under a specified preparation and squared-error loss.
[Waiting-time inference, Kiilerich–Mølmer](https://arxiv.org/abs/1411.3474v2) · [Proofs and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1959)

## Sharp risk for every finite retained alphabet

Let \(R_k(t)\) be the optimal squared error with \(k\) retained symbols after processing the entire timestamp record. For every fixed integer \(k\ge3\), define \(f(j)=j\tan(\pi/(2j))\). Then
\[
\lim_{t\to\infty}\frac{R_k(t)}{R_{\mathrm{times}}(t)}
=\begin{cases}
2f(k)/\pi & k\text{ odd},\\
[f(k-1)+f(k+1)]/\pi & k\text{ even}.
\end{cases}
\]
These limits exceed one by \(\pi^2/(12k^2)+O(k^{-4})\) as \(k\) grows. The same ideal detection, known duration, equal preparation prior and unequal positive rate assumptions apply. [Formalization request #1959](https://github.com/the-omega-institute/trureturing-requests/issues/1959)

Squared error decomposes into posterior variance and the cost of scalar quantization of the posterior mean \(y\) in units of the gap. Even records have \(y=0\). For odd records write \(y=\tanh x\), where \(x\) is half the log odds with the sign chosen for the net-energy target. The scaled path law converges to a common constant times \(\cosh x\,dx\) on bounded \(x\)-ranges, with a uniformly bounded multiplier from the signed-dwell density. The variance integral is \(\int_{\mathbb R}\operatorname{sech}x\,dx=\pi\).

The three-point limiting target law forces every limiting optimal finite alphabet to contain \(-1,0,1\). Indeed the posterior means converge to the targets in mean square, and the quantization loss is uniformly Lipschitz on \([-1,1]\). Fixing these three levels makes the even-record error zero and bounds the odd-record quantization error by an integrable tail after multiplication by \(\cosh x\). Dominated convergence gives the upper bound at fixed levels, and Fatou's lemma gives the lower bound along any convergent sequence of optimal alphabets. The excess risk constant is the minimum quantization integral with measure \((1-y^2)^{-3/2}dy\) and the three compulsory levels.

Set \(y=\sin\theta\) on either half of the interval. The angular measure is \(\sec^2\theta\,d\theta\). A zero cell of angular width \(b\) costs \(\tan b-b\). For an interior cell \([a,a+w]\), its centroid is \(\sin(a+w/2)/\cos(w/2)\), and its minimized cost is \(2\tan(w/2)-w\). This follows by integrating \((\sin\theta-q)^2\sec^2\theta\) and inserting the centroid. The last cell, ending at \(\pi/2\) with fixed level one, has the same width-dependent cost. Each ordered set of levels gives interval cells, and nearest-level assignment can only improve on any proposed interval partition with its assigned levels.

With \(n\) positive levels including one, the total angular width on this half is \(b+\sum_i w_i=\pi/2\). Convexity of the tangent minimizes the cost at \(b=w_i/2=\pi/[2(2n+1)]\). This gives the half-interval cost \(f(2n+1)-\pi/2\). Apply the same construction on the negative half, then use the strict decrease and strict convexity of \(f\) to distribute the \(k-1\) nonzero levels as evenly as possible. The two half-interval costs plus the variance integral give the formula.
