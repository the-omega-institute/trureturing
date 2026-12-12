---
bibkey: liuwild2026localtomography
authors: Zidu Liu and Dominik S. Wild
year: 2026
title: "Efficiently Learning Global Quantum Channels with Local Tomography"
doi: 10.1103/51mt-ghpn
url: https://arxiv.org/abs/2603.07037v1
claim: "Exponential decay of Choi conditional mutual information gives a local-to-global guarantee in Choi trace norm. The conclusion asks for tight diamond norm bounds using a similar approach."
strata_touched:
  - D5/S3/Quantum/ProcessReconstruction/LiuWildChoiObstruction
license: citation-only
triage: anchor
---

# Choi conditional mutual information and diamond reconstruction

Equation (3) and Definition 1 group each input reference with the corresponding output.
The exponential upper bound is uniform in the regions, with a decay
length determined by the number of middle sites. Theorem 1 controls
trace norm error for the normalized Choi state.

For every register of at least two qubits, the formal obstruction gives
two unital channels of Kraus rank two with identical data on all proper
paired windows. The trace norm of the difference of their normalized Choi states is
4/2ⁿ and their unhalved diamond distance is 2. For either channel,
the Choi conditional mutual information is bounded by
24 exp(−(log 2)|M|/2), where M is the middle region. The bound holds
in nats with the same constants at every register size. Thus any
estimate determined by those marginals has diamond error at least 1
for at least one of the two channels.

Section V already notes that system-spanning GHZ-type coherences
can escape every proper local marginal. This construction realizes the
obstruction for unital rank-two channels with a uniform CMI bound and
maximal diamond separation. The estimator result concerns exact proper
paired-window data. A guarantee on a smaller channel class or a reconstruction
using additional probes requires its own hypotheses. Appendix D treats
a bound with a dimension factor and the separate Pauli-channel case.

## Rank-one reflections of exact Markov states

Gao and Yu bound the global half trace distance of exact Markov states
by a constant times the square root of the maximum error in their two
observed marginals. For fixed endpoint dimensions at least two, the sharp uniform
modulus in the middle dimensions is of order
$\sqrt{\varepsilon}/\log^{3/2}(1/\varepsilon)$ within the following
class. Start with an arbitrary product state on $AL$ and $RC$ and
conjugate $B=L\otimes R$ by a rank-one reflection. The reflector
and both factor marginals can have arbitrary support.

Center each endpoint matrix entry against the reflected vector. Its
one-sided column is then controlled by the corresponding marginal
error. A symmetric cutoff in logarithmic spectral coordinates uses
intervals of small column mass and bounds the centered product column.
The lower bound uses the geometric two-antidiagonal construction with
binary classical endpoints. This is a static reconstruction estimate.
The unrestricted exact Markov modulus remains open.
[Gao–Yu, Corollary 3.10](https://arxiv.org/abs/2209.02240v1) · [Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1951)

## Fresh product-input discrimination

Liu–Wild §V motivates the construction through the diamond-norm question
and its discussion of GHZ-type coherence. The repository proves the
exact testing curve for this pair on n ≥ 1 qubits. Each channel has Kraus
rank two for n ≥ 2.

Each of the fixed M calls uses a fresh tensor product of single-qubit
density states and a finite POVM on that call’s full output. The policy
chooses both from the classical outcome history and a finite random seed
with the same law under both hypotheses. The optimal equal-prior and
worst-case success probabilities both equal 1 − (1 − 2/2ⁿ)^M/2. The
upper bound follows by multiplying lower bounds on conditional overlap.
Repeated all-plus inputs and a three-outcome GHZ measurement attain it
with a fair guess if every call is inconclusive. Success of at least two
thirds requires at least 2ⁿ/6 calls.

On arbitrary full-register inputs the two channels induce identical
reduced maps on every proper output subset, even with a retained
reference. In particular, their proper paired Choi marginals agree.
A GHZ input with access to the full output distinguishes them with
certainty in one call.

## Nearest-neighbor realization with environment records

On an open path of N qubits, write d = 2ᴺ and pair each input
reference with its corresponding output. For either of two explicit
channels, every proper paired marginal on s sites is the identity
divided by 4ˢ. The full normalized Choi entropy is 2 log d − (log 2)/d.
For pairwise disjoint L, M, R the paired conditional mutual information
is (log 2)/d when their union is the full path and both outer regions
are nonempty, and zero otherwise. In nats, (log 2) exp(−(log 2)|M|)
bounds it uniformly in the path length and in the regions, as
required in Definition 1.

The full normalized Choi states have unhalved trace norm difference
2/d, while the channels have unhalved diamond distance 2. Every
channel-valued estimator from all exact proper paired marginals has
worst-case diamond error at least 1 on this pair. One call on the
all-ones product input followed by a global parity measurement
identifies the channel when this probe is available.

The adjacent XOR sampler for a uniform parity class appears in Horacsek, Lee, Shinkar, Viola and Zhou, *Local Samplers for Product Distributions*, §1, p. 109:2, with attribution to Babai and Boppana–Lagarias. The channel here makes the parity constraint conditional on a designated input and proves the induced marginal and CMI formulas. [DOI](https://doi.org/10.4230/LIPIcs.ICALP.2026.109)

Lean verifies the finite record isometry and that its environment
partial trace gives the channel action on every input matrix. The
trace specializes to the repository's EnvironmentRecords qubit
trace. The accompanying paper proof establishes a ten-layer
nearest-neighbor realization with at most six ancillas per site,
including the output, from a pure product initialization. The
construction gives the same exact-data obstruction when the channels
are promised this local Stinespring realization.

## Coherent query lower bound for hidden activation on a path

Put d = 2ᴺ on the N-qubit path. For each mark a, translate each input bit
xᵢ by 1 − aᵢ before the edge-record channel. Only the input word a becomes
all ones. The original independent fair edge and site bits then yield
uniform outputs off a and the uniform parity-b law on a. In Lean the marked
CPTP oracle equals this translated path channel. Precomposing the original
record isometry by the same basis permutation and tracing the original
environment gives its action on every input matrix.

On the normalized Choi state, the translation permutes the input reference
basis and factors over any kept and discarded site sets. Every proper paired
marginal remains maximally mixed for every (a,b). The paired entropies and
conditional mutual information in Liu–Wild Definition 1 retain the
values of the original path channels. In particular the uniform bound in
nats is (log 2) exp(−(log 2)|M|), with |M| the number of middle sites.
For a fixed mark the two parities have unhalved diamond distance 2.

Any T-call protocol that reports the parity with probability at least
2/3 on every (a,b) needs T ≥ d/3. The protocol may start with an
arbitrary entangled probe and use arbitrary adaptive CPTP operations on
the query register and finite quantum memory. The decision may receive
a after the last call. The same lower bound applies to a finite POVM
whose outcomes give channel estimates with unhalved diamond error
strictly below 1 with probability at least 2/3 on every (a,b).

Ghosh, Jackson and Datta, arXiv:2611.20366v1, §3.1, Eqs. (8)–(10), give the rank-one perturbation family containing these channels as a deterministic specialization. Rosenthal, Aaronson, Subramanian, Datta and Gur, arXiv:2409.12566v4, Theorem 1.2 and §3, use rare input weights to prove a coherent query lower bound for replacement-channel certification. The path construction supplies the one-dimensional realization, proper-window equality and uniform Choi CMI for the specific family used here. [Ghosh–Jackson–Datta](https://arxiv.org/abs/2611.20366v1) · [Rosenthal et al.](https://arxiv.org/abs/2409.12566v4)

The channel model exposes the system output after the environment trace.
A known mark can be queried directly with one computational product probe
and a parity measurement. The accompanying paper proof supplies the
original ten-layer nearest-neighbor schedule from a pure product
environment. Prepending one parallel layer of local input flips realizes
the translated path family with the same ancilla count. The paper also
gives an O(d)-call product-probe algorithm under the marked family promise.

## Pure unitary Choi obstruction

For at least three sites with local dimensions at least two and total
dimension D, an output transposition of the product cyclic shift fixes
the all-zero input. Reversing the phase on that input gives a second
unitary. The distinguished Choi branch is locally orthogonal to the
rest on every paired site, so every proper paired marginal agrees.
The unhalved diamond distance is exactly two.

The two pure Choi states have conditional mutual information at most
8(1+log D)/D in nats for disjoint regions, which gives a uniform
exponential bound in the buffer length. For any pair of unitary
channels with exact matching proper paired marginals and unhalved
diamond distance Δ, a full nonempty tripartition has conditional
mutual information at least h((1−√(1−Δ²/4))/D). Here h is binary
entropy in nats. This follows from the generalized Schmidt phase
branches and the numerical range of the relative unitary. At distance
two the lower bound is h(1/D), giving the same asymptotic order as
the construction.

The observation model gives the exact proper paired Choi marginals.
Complete local-output maps that accept arbitrary full-register inputs
are covered by the separate unitary reconstruction theorem. A bounded
causal radius can connect these observation models by putting each full
input cone inside the measured paired window.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1340) · [Generalized Schmidt classification](https://arxiv.org/abs/0808.2938) · [Complete local-output maps](../../Blueprint/D5/S3/Quantum/ProcessReconstruction/ExactConstantOne.md)

## Exact conditional-information budget for hidden diamond separation

Let two channels have common input dimension $D$, normalized paired
Choi states $\rho_\pm$, and unhalved diamond distance $\Delta$.
On a full tripartition $A,B,C$, suppose their $AB$ and $BC$
marginals agree. Let $I_\pm=I(A:C\mid B)_{\rho_\pm}$ and let
$h$ be binary entropy in nats. Then

$$
\max(I_+, I_-)\ge\frac{I_++I_-}{2}
  \ge \frac{\log 2-h(1/2+\Delta/4)}{D}.
$$

The average CMI equals the CMI of the mean Choi state plus the
full Choi Holevo information of the equiprobable channel label.
The normalized Choi experiment implements an optimal pure-input
diamond test by filtering its input reference with probability $1/D$
under either channel. The conditional binary error is $1/2-\Delta/4$,
which gives the entropy term. For unequal marginals the same lower
bound holds for the average CMI plus $\chi_{AB}+\chi_{BC}-\chi_B$,
where $\chi_R$ is the label's Holevo information in region $R$.

The marked path construction with binary outputs attains the bound at every distance.
At a single marked basis input, give the two parity classes
probabilities $1/2\pm\Delta/4$ with opposite signs for the two
channels, and sample uniformly within each class. All other inputs
give uniform output. Every proper paired marginal agrees, and the
marked product input attains the diamond distance. The CMI of each
channel is exactly the displayed bound on each full tripartition with
nonempty outer regions.

For a chain of $n\ge 2$ sites with common local input dimension $d\ge2$,
binary output registers and CMI bound $C_0 e^{-\kappa|B|}$ with $C_0>0$
for every tripartition, the largest
indistinguishable diamond distance from all exact proper paired
marginals is $2s$, where $s\in[0,1]$ solves

$$
\log 2-h((1+s)/2)=\min\{\log 2, C_0 d^n e^{-\kappa(n-2)}\}.
$$

The endpoint-site partition yields the bound, and the marked channels
attain it under the same promise. For $\kappa>\log d$ the diameter
decays at exponential rate $(\kappa-\log d)/2$. At equality it is
constant in $n$, and below that threshold it eventually equals two.
The result concerns the diameter of the class sharing exact records.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1932)

## Sharp exponential ambiguity from short contiguous windows

Consider $n$ paired sites with input dimension $d$ per site and exact
contiguous Choi windows of length $k<n$. Suppose every ordered
tripartition obeys the CMI bound $C_0 e^{-\kappa|B|}$. Write $W(n,k)$
for the largest unhalved diamond distance between channels sharing
those observations, and set $f(s)=\log 2-h((1+s)/2)$ for $0\le s\le1$.
For $k\ge2$, the general upper bound is

$$
f(W(n,k)/2)\le C_0 d^n(n-k)e^{-\kappa(k-1)}.
$$

Every window carries zero Holevo information about the channel label.
When one site is added to the observed prefix, the increase in label
information is bounded by the mean conditional mutual information
across the final $k-1$ sites of the preceding prefix. Summing those
increases and applying the Choi filter gives the bound.

Binary-output channels give a matching exponential lower bound. Each
prefix site before the last $k+1$ sites records whether every input mark
has matched up to that site. Only a fully marked input activates an
opposite parity bias on the final $k+1$ outputs. Every $k$-site window
omits a parity bit. A buffer containing a prefix flag screens the two
outer regions. A buffer wholly inside the suffix has length at most $k$
when the right region is nonempty. Its CMI is bounded by the divergence
from the unbiased output law, $f(s)/d^n$ for bias $s$.

For $k/n\to\alpha\in(0,1)$ and $\kappa\alpha>\log d$, the exponential
decay rate of $W(n,k)$ is exactly $(\kappa\alpha-\log d)/2$. For
$\kappa\alpha<\log d$ the distance stays bounded below, and reaches two
under the nonempty-buffer promise. If the promise includes the empty
buffer and the constant $C_0$ is small, a fixed biased initialization
controls that case at a constant factor in distance. The logarithmic window for
binary outputs is treated below.
The exact-data minimax reconstruction error lies between $W(n,k)/2$
and $W(n,k)$.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1933)

## Sharp logarithmic width for short windows

Even with binary local outputs, the sharp order for
fixed $d\ge2$, $C_0>0$ and $\kappa>0$, uniformly for $1\le k<n$, is

$$
W(n,k)\asymp\min\{1,\sqrt{(n-k)d^n e^{-\kappa k}}\}.
$$

The upper bound from the Choi Holevo estimate holds in every output
dimension. For the binary lower bound, an alternating suffix covers
the critical logarithmic window, and a centered matching with
directional flags covers wider windows. Both constructions obey the
CMI promise on arbitrary ordered buffers, including disconnected and
empty buffers. [All-width binary proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1934#issuecomment-7640890400)

A separate three-symbol construction uses an inactive prefix flag,
which screens the two sides
of any nonempty ordered buffer after conditioning on inactivity.
Conditioned on activity, the output bits form independent weakly
correlated pairs on a matching of sites at distance (k).
A (k)-site window sees at most one end of each pair, and at most
((k-|B|)_+) matched pairs cross an ordered buffer (B).

A marked product input sets the active probability to a fixed
constant and reveals order $n-k$ independent parity samples. Their
joint testing distance accounts for the square-root factor. At an
interior critical fraction the transition is centered at
$(n\log d+\log n)/\kappa$. The ambiguity tends to zero exactly when
$\kappa k-n\log d-\log(n-k)$ tends to positive infinity.
With three symbols, keep the inactive prefix flag as 0 or 1.
An active site emits 2 for a usual bit and 1 for a rare bit.
Any observed 2 certifies activity. If a buffer of size (b)
misses activity, it sees only rare bits in the active branch.
Choosing the one-site rare probability at most (lambda) and the
two-site rare probability on a matched edge at most (lambda^2)
bounds the missed-activity probability by ((q/d^n)lambda^b),
where (q) is the seed probability. Take (e^kappalambda<1)
and use binary entropy to bound the extra CMI due to ambiguity
about activity. A fixed small (q) also controls the empty buffer.
This gives the stated order for every fixed decay exponent.
[Three-symbol proof and Lean target](https://github.com/the-omega-institute/trureturing-requests/issues/1934#issuecomment-7640574191)

## Binary outputs at the critical logarithmic width

Fix \(\kappa>\log d\), put \(\alpha=(\log d)/\kappa\), and fix
\(0<\zeta<1\). With binary outputs and the original CMI promise on all
ordered buffers, including disconnected and empty buffers, the sharp
order
\[
 W(n,k)\asymp_{d,C_0,\kappa,\zeta}
 \min\{1,\sqrt{(n-k)d^n e^{-\kappa k}}\}
\]
holds for \(k\le(2-\zeta)\alpha n\). This includes the logarithmic
transition at \(k/n\to\alpha\) for every \(\kappa>\log d\).
[Proof and Lean target](https://github.com/the-omega-institute/trureturing-requests/issues/1934#issuecomment-7640390846)

For \(0<\kappa<\log(d^2+1)\), the same order holds for every width
under the full ordered-buffer promise. Use an alternating active
word throughout the chain. Choose bounds \(a\) and \(\lambda\) for
the probabilities of a usual symbol and a flip with \(a+\lambda>1\),
\(e^\kappa\lambda\le1\), and \(e^\kappa a<d^2\). The active pair law
can obey the corresponding product bounds for small parity bias.
Each nonincreasing word agrees with at most \(\lceil n/2\rceil\)
usual symbols. Keeping the probability factors for both usual and
flipped symbols then bounds the ambiguity term by a polynomial in
\(n\) times \((\sqrt{\max(1,e^\kappa a)}/d)^n\).
[Alternating binary construction](https://github.com/the-omega-institute/trureturing-requests/issues/1934#issuecomment-7640425743)

The inactive channel outputs a nonincreasing prefix flag for the marked
input, with a shared Bernoulli seed. If an inactive buffer observes only
ones, the entire left record is fixed. A zero in the buffer makes the
flag on the right zero and separates the remaining input references.
In the active branch the initial prefix stays one. All weak parity
signals are placed in a suffix of length \(k+M\), with \(M\) disjoint
pairs at distance \(k\) and \(M\) at least a fixed fraction of \(n-k\).
The active suffix uses a noisy alternating word with the same one-site
error marginals in both hypotheses. A buffer that touches the initial
prefix either certifies inactivity or fixes the left record, giving
zero CMI.

A buffer wholly in the suffix contributes only the CMI of pairs crossing
its two sides and the entropy of an ambiguous activation. At most
\((k-|B|)_+\) pairs cross. Any inactive word on the buffer extends to a
nonincreasing word on the suffix. Such a word agrees with the alternating
word on at most half the suffix plus one position. This bounds the
probability of ambiguous activation by the marked-input probability
times a geometric noise factor, and does not require the buffer to be
connected. The equal local pair marginals give exact window equality.
The marked product input reveals all \(M\) independent parity samples.

### Centered pairs for wider binary windows

For \(\kappa>\log d\), fix any \(\beta>(\log d)/\kappa\).
For \(k\ge\beta n\), put \(m\) disjoint distance-\(k\) pairs in a
central interval of length \(k+m\), with \(m\) a small fixed fraction
of \(n-k\). Every other site outputs a deterministic flag, looking
toward the left end on the left half and toward the right end on the
right half. The unperturbed data bits are fair and independent.
The pair perturbations occur only on the marked input when both
flags survive.

When a buffer observes live flags of both types, the unperturbed tail
laws are the same in the active and inactive branches. The conditional
density difference from the product of marginals has a linear term
for pairs directly joining the tails and a quadratic term for shared
activation. The corresponding CMI bounds are of order \(t^2\) and
\(t^4\) in the pair bias. The fourth-order term requires data sites
on both tails, so the ordered buffer has at most \(k+m-2\) sites.
This confines the fourth-order cost to a length for which it fits
the required exponential bound. A buffer that reads flags from only
one direction either fixes the corresponding tail completely or is
short enough for the unconditioned relative-entropy bound. Buffers
with only data sites have low CMI because those sites occupy a
small central interval.

This width range overlaps the alternating suffix range for every
fixed \(\kappa>\log d\), giving the uniform binary result stated
above. [Centered matching proof](https://github.com/the-omega-institute/trureturing-requests/issues/1934#issuecomment-7640890400)

For the contiguous-buffer restriction the same sharp order holds
uniformly over all widths and decay exponents. In a period of six
sites, two neighboring binary outputs store the opposite flags across
one cut, and four sites carry the data. A phase of the period preserves
at least one third of the possible distance-\(k\) edges. Every interval
of length at least seven contains a complete marker. The total
correlation handles shorter intervals after a uniform choice of seed
probability. [Periodic marker proof](https://github.com/the-omega-institute/trureturing-requests/issues/1934#issuecomment-7640319349)

## Trace-distance uncertainty in the windows

Let $\epsilon$ be the maximum half trace distance between the two
candidates' normalized $k$-site windows, and let $\Delta$ be their
unhalved diamond distance. Write $D=d^n$. Choose an overlap of $b$
sites with $1\le b<k$, and put $m=\lceil(n-k)/(k-b)\rceil$. If both
candidates have conditional mutual information at most $e_b$ across
every buffer of size $b$, then

$$
\log 2-h(1/2+\Delta/4)\le D\left[m e_b+(m+1)(\log 2)\epsilon\right].
$$

The prefix Holevo identity now retains the label information in
each appended window. Audenaert's telescopic relative-entropy
bound controls this information by the window trace distance.
The postselected Choi test supplies the factor $D$ inside the
quadratic error estimate. [Audenaert](https://arxiv.org/html/1102.3040#S4)

For Choi states diagonal in a common product basis, conditional
stitching gives the bound

$$
\Delta\le\min\{2,\,4\sqrt{D m e_b}+2D m e_b+2D(2m+1)\epsilon\}.
$$

The stitching relative-entropy loss is the sum of the relevant
conditional mutual informations. The Hellinger estimate is taken
on one input block of mass $1/D$. The comparison of the stitched
laws has a linear total variation cost in the window errors.

For inconsistent classical reports, a linear program fits window
laws that agree on their consecutive overlaps. Stitch the fitted
laws and normalize each input block to obtain an output law for
that input. This gives a trace-preserving estimator with the same
order of error as the classical bound.

When all ordered conditional mutual informations with nonempty
buffer vanish, the classical diameter has order
$\min\{1,D(n/k)\epsilon\}$ for local output dimension at least five.
The two recorded flags screen all buffers. On the active branch
one channel outputs all zeros and the other outputs independent
rare bits. A $k$-site window sees this branch with probability
proportional to $1/D$, while the marked input makes the branch
probability constant. The full output also provides more chances
to see a rare bit.

The quantum exact Markov class admits nonlinear instability already
on three output sites of dimensions $2,4,2$. Begin with a product of
two weakly entangled pairs with Schmidt amplitudes proportional to
$1,t$. Apply a controlled phase to the two middle qubits to obtain
the second state. Both states have zero CMI. The overlapping
two-site marginals differ by order $t^3$, and the full states
differ by order $t^2$. Replacer channels transfer these distances to
the paired Choi experiment.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1936)

## Sharp stability for pure quantum Markov states

For two pure tripartite states with $I(A:C\mid B)=0$, let $\epsilon$
be the maximum half trace distance between their $AB$ and $BC$
marginals. Their global half trace distance is at most
$\min\{1,9\epsilon^{2/3}\}$. The constant is independent of all three
dimensions and the bound includes different reduced supports. The
controlled-phase example attains the exponent whenever
$\dim A,\dim C\ge2$ and $\dim B\ge4$. When $\dim B\le3$ or either
outer dimension is one, the sharp exponent is one for every
nonsingleton pure class.

The Markov condition makes the outer marginal of a pure state a
product. Purifying that product gives two commuting projections
onto the links of the first state. The observed trace distances
bound the second state's components retained by exactly one
projection and the two marginal root fidelities of the component
discarded by both. The outer marginal of that last component is
dominated by a product state times a constant. The relative entropy
chain rule then bounds its amplitude by order $\epsilon^{2/3}$.
A separate proof recovers the middle-system coefficient vectors
from two ordered products of observed marginal blocks.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1937)

## Sharp reconstruction with a shared middle marginal

For two exact Markov states with the same middle marginal `μ`, let
`ε` be the larger half trace error of the `AB` and `BC` marginals.
With the endpoint dimensions fixed at two or larger, the worst-case
global half trace distance has sharp order `ε^(2/3)` uniformly in the
middle dimension and spectrum. The two Markov decompositions may differ.

Work on the support of `μ`. In each state's own Markov decomposition,
the conditional links commute after independent conjugations by
powers `μ^(it)`. Use Fourier multipliers for the differences of
logarithmic eigenvalues of `μ`. A smooth cutoff at absolute frequency
`2N` removes a tail with trace norm `O(exp(−N))`.
Ordering the two conditional factors and grouping consecutive
frequency bands bounds the retained difference by
`O(ε exp(N/2))`. Taking `N` of order `(2/3) log(1/ε)` gives the
stated exponent. The powers of `μ` used here are defined by its
spectrum. A locally dephased controlled-phase pair attains the rate
with binary endpoints.

The earlier fixed-dimension proof pairs the reciprocal intermediate
eigenvalues $t$ and $ab/t$ for a block with endpoint eigenvalues $a,b$.
For one fixed $\mu$, its smallest positive eigenvalue also gives a
linear bound with a spectrum-dependent constant.
[Exact Markov structure](https://arxiv.org/abs/quant-ph/0304007) · [Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1939)

## Stability with changing middle marginals

Take two exact quantum Markov states and let $\epsilon$ be the
maximum half trace distance of their $AB$ and $BC$ marginals.
For fixed endpoint dimensions there are two bounds uniform in the
middle dimension. With $\delta_T=T(\rho_B,\sigma_B)$ and
$h=\|\sqrt{\rho_B}-\sqrt{\sigma_B}\|_2$, they have order
$\epsilon^{2/3}+\sqrt{\delta_T}$ and
$\epsilon^{2/3}+h\sqrt{1+\log_+(1/h)}$, respectively.
The root-distance term is zero at $h=0$. Both bounds allow singular
and noncommuting middle marginals with different supports.

For the trace-distance bound, form the direct sum of the two Markov
states and take the commutator with the swap of the summands.
The exact chain rule for the reciprocal reconstruction formula
yields two input error terms and three middle spectral terms.
An output filter and Fourier estimates on the divided differences
control the three middle terms uniformly in the middle dimension.
For the root-distance bound, mixed Fourier multipliers compare
frequency bands across the two middle spectra. Grouping consecutive
bands bounds the right spectral switch without a cost proportional
to the interval length. The left switch decays with frequency.
A Hilbert–Schmidt square estimate then controls the sum over retained
bands. [Square-root logarithmic proof](https://github.com/the-omega-institute/trureturing-requests/issues/1942#issuecomment-7611677398)

Grouping an entire frequency triangle inside the trace norm gives a
further dimension-uniform bound of order
$\epsilon^{2/3}+h(1+\log(2+\log_+(1/h)))^2$. The root term again
vanishes at $h=0$. The two-dimensional Fourier kernel of the triangular
sum has Wiener norm $O(\log^2(2+J))$ at cutoff index $J$.
[Iterated logarithmic proof](https://github.com/the-omega-institute/trureturing-requests/issues/1942#issuecomment-7611913058)

With binary endpoints and a nine-dimensional middle system, the reflected
pair has $T(\rho,\sigma)$ of order $h$ and $\epsilon^{2/3}=o(h)$.
A term smaller than order $h$ therefore cannot suffice. For rank-one
middle reflections of a single product sector, and their independent
direct sums with unequal sector weights, $\epsilon^{2/3}+h$ suffices.
Removing the logarithm for general exact Markov pairs remains open.
[Witness and log-free bound](https://github.com/the-omega-institute/trureturing-requests/issues/1942#issuecomment-7611862163)

At fixed dimensions the global half trace distance is bounded by
$O(\epsilon^{2/3}+\sqrt{\delta})$, where
$\delta=\|\rho_B-\sigma_B\|_{\mathrm{op}}$. The estimate allows
singular and noncommuting middle marginals. In particular the
two-thirds rate holds when $\delta=O(\epsilon^{4/3})$.

The proof uses the reciprocal intermediate eigenvalues $t$ and
$ab/t$ from the two multiplication orders. The smooth coefficient
$t/(t^2+ab+\tau^2)$ gives a bias of order $\tau$. The error in
the two observed marginals contributes order $\epsilon/\sqrt{\tau}$.
Three divided differences control changes of the middle spectrum
by order $\delta/\tau$.

The two-thirds rate also holds without the smallness condition
on $\delta$ when the two Markov decompositions use a common
product eigenbasis of the middle system. Their tensor layouts
in that basis may differ. This covers commuting middle marginals
whose positive eigenvalues are simple. In each ordered product
there is at most one intermediate basis index for a given output
matrix block. The larger of the two intermediate weights yields
the bound and the weak-link example gives the matching exponent.
[Proofs and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1942)

## The dimension threshold for linear quantum Markov stability

Put $T_{AB}=T(\rho_{AB},\sigma_{AB})$ and define $T_{BC}$ and $T_B$
in the same way. Here $T$ is half trace distance. Suppose each state
has a Markov decomposition of $B$ with a one-dimensional tensor
factor in each sector. The sectors, orientations and middle states
can differ. The global half trace distance satisfies
\[
T(\rho,\sigma)\le \min\{1,d_B(T_{AB}+T_{BC}+T_B)\}
                 \le \min\{1,3d_B\epsilon\},
\qquad \epsilon=\max(T_{AB},T_{BC}).
\]
A singular value decomposition of the overlap between each pair of
sectors puts their compressed marginal differences in compatible
row and column bases. The larger singular value determines which
positive link block controls the error. Summing the rectangular
trace-norm estimates gives the dimension factor $d_B$.

Every sector has a one-dimensional factor when $d_B\le3$, so the
linear bound then holds for all exact quantum Markov states. A
one-dimensional endpoint makes one measured marginal the whole
state. For $d_B\ge4$ with both endpoints nontrivial, the mixed
weak-link example in #1939 rules out a uniform linear bound.
Thus these dimensions give the exact threshold for Lipschitz
stability. [Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1945)

## The sharp trace exponent at middle dimension four

For exact quantum Markov states with $d_B=4$, put
$\epsilon=\max\{T(\rho_{AB},\sigma_{AB}),T(\rho_{BC},\sigma_{BC})\}$,
where $T$ is half trace distance. There is an absolute
constant $C$ independent of both endpoint dimensions such that $T(\rho,\sigma)\le C\epsilon^{2/3}$.
The mixed weak-link example from request #1939 attains the exponent
when both endpoints have dimension at least two.

A uniform lower bound on either second-largest middle eigenvalue gives
a linear estimate. In that regime the proof either uses invertibility
of the middle marginal or aligns the two-dimensional upper spectral
subspaces and controls their rectangular blocks. Near rank one, the
principal block gives endpoint states for centering the two links.
The observed marginals identify the two single-link directions through
their coherences or diagonal contrasts. The remaining phase controls
the component where both links vary. Choosing the stronger of its two
marginal estimates gives the two-thirds rate. A comparison to a state
whose sectors all have a one-dimensional factor obeys a linear bound
throughout dimension four.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1946)

## Linear stability with a commuting link per sector

For each positive-weight Markov sector write its two normalized
link states as $\alpha_{AL}$ and $\beta_{RC}$, with factor marginals
$P=\alpha_L$ and $Q=\beta_R$. Suppose every such sector of both states
satisfies $[\alpha_{AL},I_A\otimes P]=0$ or
$[\beta_{RC},Q\otimes I_C]=0$. Then
$T(\rho,\sigma)\le\min\{1,(d_B^4+2d_B^3)\epsilon\}$.
The sector decompositions and the commuting sides may differ. The
bound covers singular and noncommuting middle marginals and its
constant is independent of both endpoint dimensions.

The conditional operator for a commuting link has matrix blocks
of trace norm at most one in any eigenbasis of its sector's middle
marginal. For two sectors with the same orientation, two ordered
product identities let the larger outer weight control each
rectangular output block. For opposite orientations the two
conditionals give a direct product difference identity. This covers
sectors with two nontrivial factors, for example an entangled link
with a maximally mixed factor marginal. The exponent is optimal
when either endpoint is nontrivial.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1948)

## The sharp exponent at fixed middle dimension

Let $d_B=\dim B$ and $n=\lfloor\sqrt{d_B}\rfloor$. For arbitrary
exact quantum Markov pairs, including different HJPW decompositions
and noncommuting or singular middle marginals,
\[
T(\rho,\sigma)\le\min\{1,27d_B^4\epsilon^{n/(2n-1)}\},
\qquad
\epsilon=\max\{T(\rho_{AB},\sigma_{AB}),T(\rho_{BC},\sigma_{BC})\}.
\]
The constant is independent of both endpoint dimensions. The upper
bound also holds when $n$ is any common bound on the smaller factor
dimension in each supported Markov sector.

The proof compares two filtered products of the observed marginals
in the separate middle eigenbases. The two intermediate weights
multiply to the product of the outer weights. An interval without
an intermediate weight controls the first approximation error.
Collecting the second error by intermediate weight makes it
estimable from an observed marginal even when the middle
eigenbases differ.

For $n\ge2$, a reflection on two adjacent anti-diagonals of an
$n\times n$ middle tensor sector gives local error of order
$z^{2n-1}$ and global error of order $z^n$. The exponent is sharp
when both endpoint dimensions are at least two. It is $2/3$ for
middle dimensions four through eight and $3/5$ for nine through
fifteen. In dimensions at most three the exponent is one. Over
unbounded middle dimensions, Gao–Yu's $1/2$ is the optimal power,
and the precise dimension-uniform modulus remains open.
[Proof, attribution and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1951)

## Verified locator

PRX Quantum 7, 043015, PDF p. 4, Eq. (3) and Definition 1,
p. 5, Theorem 1, and p. 9,
§V, the paragraph asking for tight diamond norm bounds. PDF p. 10
discusses invisible GHZ-type coherences. Appendix D
relates the two norms. The open-question paragraph is also in arXiv v1,
p. 7, §V. [DOI](https://doi.org/10.1103/51mt-ghpn) · [Source](https://arxiv.org/abs/2603.07037v1) · [Journal PDF](https://harvest.aps.org/v2/journals/articles/10.1103/51mt-ghpn/fulltext)
