# Finite path bounds for information engines

## Abstract

The Gibbs diagonal floor yields a strict coefficient in the finite cascade work bound.

**Definition 1.1 (Block restriction).**

$$\operatorname{blockRestriction}\left(K, b, u, v\right) = \sum_{c} K\left((b, u), (c, v)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.blockRestriction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For a finite block type B and memory type R, fix the incoming block b. Sum over the outgoing block c. The indices u and v are incoming and outgoing memory states.

**Definition 1.2 (Physical cycle).**

$$\begin{aligned}K: \operatorname{Matrix}\left(X, X, \mathbb{R}\right), e: X \to \mathbb{R}\\0 \le K\left(x, y\right),\quad \sum_{y} K\left(x, y\right) = 1\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.Cycle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

The state type X is finite with decidable equality. A cycle has a nonnegative row-stochastic kernel K and a real dimensionless energy e. The kernel conditions hold for all states x and y.

**Definition 1.3 (Endpoint work).**

$$\operatorname{work}\left(C, x, y\right) = C.\operatorname{energy}\left(y\right) - C.\operatorname{energy}\left(x\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.work` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For a cycle C and states x and y, work is the endpoint energy increase in units of kT.

**Definition 1.4 (Successor-state path).**

$$\begin{aligned}\operatorname{Path}\left(X, 0\right) = \operatorname{PUnit}\\\operatorname{Path}\left(X, n+1\right) = X \times \operatorname{Path}\left(X, n\right)\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.Path` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For any type X and natural number n, a path records the n successor states. The empty path has the unit type in the same universe as X.

**Definition 1.5 (Finite path instance).**

$$\begin{aligned}\operatorname{pathFintype}\left(n\right): \operatorname{Fintype}\left(\operatorname{Path}\left(X, n\right)\right)\\\operatorname{pathFintype}\left(0\right) = \operatorname{inferInstanceAs}\left(\operatorname{Fintype}\left(\operatorname{PUnit}\right)\right)\\\operatorname{pathFintype}\left(n+1\right) = \operatorname{inferInstanceAs}\left(\operatorname{Fintype}\left(X \times \operatorname{Path}\left(X, n\right)\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.pathFintype` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Given a finite X, use the unit instance at zero and the product instance at a successor, with pathFintype n as the instance for the tail.

**Definition 1.6 (Conditional path probability).**

$$\begin{aligned}\operatorname{pathProbability}\left([], x, p\right) = 1\\\operatorname{pathProbability}\left(C :: cs, x, (y, p)\right) = C.\operatorname{kernel}\left(x, y\right) \cdot \operatorname{pathProbability}\left(cs, y, p\right)\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.pathProbability` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For a list of physical cycles on finite X and starting state x, the path has one successor per cycle. In the recursive clause y is the first successor and p is the tail.

**Definition 1.7 (Path work).**

$$\begin{aligned}\operatorname{pathWork}\left([], x, p\right) = 0\\\operatorname{pathWork}\left(C :: cs, x, (y, p)\right) = \operatorname{work}\left(C, x, y\right) + \operatorname{pathWork}\left(cs, y, p\right)\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.pathWork` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For the same cycle and path scope, add the work of the first transition to the tail work.

**Definition 1.8 (Cycles of a loaded tape).**

$$\begin{aligned}\operatorname{tapeCycles}\left(stages, []\right) = []\\\operatorname{tapeCycles}\left(stages, b :: tape\right) = [\operatorname{loadBlock}\left(b\right)] ++ stages ++ \operatorname{tapeCycles}\left(stages, tape\right)\\\left(K_{\operatorname{load}}\right)\left(x, y\right) = 1_{y = (b, x_{2})},\quad \left(e_{\operatorname{load}}\right)\left(x\right) = 0\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapeCycles` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For finite decidable block and memory types, each input block b inserts a deterministic load before the list of stages. The load fixes the memory coordinate and has zero energy at every state. The two plus signs denote list concatenation.

**Definition 1.9 (Tape memory transfer).**

$$\begin{aligned}\left(K_{(t, C)}\right)\left(x, y\right) = C.\operatorname{kernel}\left(x, y\right) \cdot \exp\left(t \cdot \operatorname{work}\left(C, x, y\right)\right)\\\operatorname{tapeTransfer}\left(t, stages, tape\right) = \prod_{b \in tape} \operatorname{blockRestriction}\left(\prod_{C \in stages} K_{(t, C)}, b\right)\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapeTransfer` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

The real tilt t is arbitrary. Both matrix products follow their list order and use the identity for the empty list. The inner product runs over stages on block and memory pairs. The outer product acts on memory alone.

**Definition 1.10 (Joint tape path weight).**

$$\operatorname{tapePathProbability}\left(stages, tape, b_{0}, \mu, (u, p)\right) = \mu\left(u\right) \cdot \operatorname{pathProbability}\left(\operatorname{tapeCycles}\left(stages, tape\right), (b_{0}, u), p\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapePathProbability` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

The path consists of the initial memory u and the successors p for the loaded cycle list. The initial block is b₀. The definition accepts any real weights on memory.

**Definition 1.11 (Joint tape path work).**

$$\operatorname{tapePathWork}\left(stages, tape, b_{0}, (u, p)\right) = \operatorname{pathWork}\left(\operatorname{tapeCycles}\left(stages, tape\right), (b_{0}, u), p\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapePathWork` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

The same joint path supplies the starting memory and the successors. Work is computed on the full loaded cycle list.

**Definition 1.12 (Endpoint ratchet).**

$$\begin{aligned}K\left(x, y\right) \cdot \exp\left(-e\left(x\right)\right) = K\left(y, x\right) \cdot \exp\left(-e\left(y\right)\right)\\0 < \delta \le K\left(x, x\right)\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.Ratchet` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

A ratchet extends a physical cycle on finite decidable X by detailed balance at its energy e and a real floor δ. The balance holds for all pairs of states and the floor bound holds at each state.

**Definition 1.13 (Cascade diagonal floor).**

$$\operatorname{cascadeFloor}\left(stages\right) = \prod_{C \in stages} C.\operatorname{floor}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.cascadeFloor` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

The product is over the diagonal floors of the stages in a list of ratchets. The empty cascade has floor one.

**Definition 1.14 (Weighted mean tape work).**

$$\operatorname{meanWork}\left(stages, tape, b_{0}, \mu\right) = \sum_{(u, p)} \operatorname{tapePathProbability}\left(stages, tape, b_{0}, \mu, (u, p)\right) \cdot \operatorname{tapePathWork}\left(stages, tape, b_{0}, (u, p)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.meanWork` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Sum over all initial memories and paths of the loaded cycle list. The input weights are arbitrary; the expression is an expectation when they form a probability law.

**Definition 1.15 (Ratchet from a reversible half-time cycle).**

$$\begin{aligned}\operatorname{ofHalfTime}\left(Q\right).\operatorname{kernel} = Q.\operatorname{kernel}^{2}\\\operatorname{ofHalfTime}\left(Q\right).\operatorname{energy} = Q.\operatorname{energy}\\\operatorname{ofHalfTime}\left(Q\right).\operatorname{floor} = \min_{x} \frac{\exp\left(-Q.\operatorname{energy}\left(x\right)\right)}{\sum_{y} \exp\left(-Q.\operatorname{energy}\left(y\right)\right)}\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.ofHalfTime` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

The finite decidable state type is nonempty. The input cycle Q satisfies Gibbs detailed balance with its endpoint energies. The minimum is over all states and the fraction is the normalized Gibbs mass.

**Definition 1.16 (Ratchet on active coordinates).**

$$\begin{aligned}\left(K_{\operatorname{lift}}\right)\left(x, y\right) = K\left(\alpha, \beta\right) \cdot 1_{\iota = \kappa},\quad \left(e_{\operatorname{lift}}\right)\left(x\right) = e\left(\alpha\right)\\\delta_{\operatorname{lift}} = \delta\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.lift` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Given a ratchet on X and a splitting equivalence from block and memory pairs to X × Y, write the images of x and y as (α,ι) and (β,κ). All coordinate types are finite with decidable equality. The lifted kernel uses the indicator of equal inactive coordinates.

**Definition 1.17 (Finite Gibbs-reversible generator).**

$$\begin{aligned}Q: \operatorname{Matrix}\left(X, X, \mathbb{R}\right),\quad e: X \to \mathbb{R}\\x \neq y \implies 0 \le Q\left(x, y\right)\\\sum_{y} Q\left(x, y\right) = 0\\Q\left(x, y\right) \cdot \exp\left(-e\left(x\right)\right) = Q\left(y, x\right) \cdot \exp\left(-e\left(y\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.Generator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

The state type is finite with decidable equality. A generator has real rates Q and dimensionless energy e. Its off-diagonal sign, zero row sums and detailed balance hold for every relevant state or state pair.

**Definition 1.18 (Finite-time physical cycle).**

$$\begin{aligned}\operatorname{cycle}\left(G, t\right).\operatorname{kernel} = \exp\left(t \cdot G.\operatorname{rates}\right)\\\operatorname{cycle}\left(G, t\right).\operatorname{energy} = G.\operatorname{energy}\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.cycle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For a generator G and a real time t with t ≥ 0, take the matrix exponential and retain the generator energy. The resulting kernel is row stochastic.

**Definition 1.19 (Finite-time ratchet).**

$$\begin{aligned}\operatorname{ratchet}\left(G, t\right).\operatorname{kernel} = \exp\left(t \cdot G.\operatorname{rates}\right)\\\operatorname{ratchet}\left(G, t\right).\operatorname{energy} = G.\operatorname{energy}\\\operatorname{ratchet}\left(G, t\right).\operatorname{floor} = \min_{x} \frac{\exp\left(-G.\operatorname{energy}\left(x\right)\right)}{\sum_{y} \exp\left(-G.\operatorname{energy}\left(y\right)\right)}\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.ratchet` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

The state type is finite, decidable and nonempty and the real time is nonnegative. The reversible kernel at half the interaction time yields the floor in the full-time ratchet. The minimum ranges over all states.

**Theorem 1.20 (Restricting the input block loses diagonal mass).**

$$\sum_{u} \sum_{c} K\left((b, u), (c, v)\right) \le M - (M-1) \delta$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.blockRestriction_colSum_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For a finite column-stochastic matrix on block and memory pairs, fix the incoming block and the outgoing memory. The sum over the incoming memories and outgoing blocks is at most M minus (M minus one) times delta, where M is the number of blocks and delta is any real uniform lower bound on the diagonal. Each other block excludes its own diagonal entry from the associated column.

**Theorem 1.21 (The physical path sum contracts to memory transfers).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.physical_pathSum`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.physical_pathSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

For a deterministic block list and any joint initial memory weights, the finite sum of the path probabilities times exp of the real tilt times the extracted work equals the initial row times the ordered product of block-restricted transfer matrices times the all-ones column. Each cycle contributes its endpoint energy increment in units of kT. The deterministic switch at the start of each segment loads the input block, retains memory and contributes zero work. This is the segment-first ordering of Merhav, arXiv:2611.33984v1, Section 3 and Appendix D.

**Theorem 1.22 (The finite path law preserves the initial mass).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapePathProbability_sum`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapePathProbability_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Summing the probability products over the initial memory and all successive states gives the sum of the initial memory weights. The zero tilt reduces each cycle to its row-stochastic kernel.

**Theorem 1.23 (The finite mean-work bound has a strict per-block coefficient).**

Lean statement: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.meanWork_le`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.meanWork_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Fix any finite cascade of Gibbs-balanced endpoint kernels with strictly positive diagonal floors and a normalized joint initial memory law. With M greater than one blocks, S memory states and J input blocks, the mean extracted work in units of kT is at most log S plus J times log lambda. Here delta is the product of the stage floors and lambda equals M minus (M minus one) times delta, so one is at most lambda and lambda is strictly below M. The bound holds for every deterministic block list.

**Theorem 1.24 (Repeating an input block with singleton memory).**

$$\operatorname{meanWork}\left([C], \operatorname{replicate}\left(J, b\right), b_{0}, \mu\right) = J \cdot \sum_{y} C.\operatorname{kernel}\left((b, r), y\right) \cdot \operatorname{work}\left(C, (b, r), y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.oneStage_meanWork` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Neri Merhav (2026). *Universal Work Extraction from Individual Sequences by Finite–State Information Engines*. URL: <https://arxiv.org/abs/2611.33984v1>.

*Commentary.*

Take a single stage, a subsingleton memory type with a specified state r, and J repetitions of the same incoming block. The initial memory weights are real and their sum is one. The statement allows signed weights without a pointwise nonnegativity premise. Here normalization forces the sole state's weight to be one. The weighted mean work is J times the expected endpoint energy increment for that block. The deterministic load resets the incoming block at each segment, and the unique memory state carries no information between segments.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.Cycle`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.Generator`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.Path`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.Ratchet`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.blockRestriction`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.blockRestriction_colSum_le`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.cascadeFloor`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.cycle`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.lift`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.meanWork`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.meanWork_le`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.ofHalfTime`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.oneStage_meanWork`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.pathFintype`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.pathProbability`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.pathWork`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.physical_pathSum`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.ratchet`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapeCycles`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapePathProbability`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapePathProbability_sum`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapePathWork`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.tapeTransfer`
- Truth anchor: `D5/S3/StatisticalMechanics/FiniteStateWorkPathBound.work`
