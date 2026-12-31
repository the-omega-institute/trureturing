# How a work guarantee for one block extends to an entire tape

## Abstract

A backward bound on work gives a uniform guarantee for the forward tape fold.

First consider a finite nonempty block set B with decidable equality. Let L be a natural number, I(L) the indices from zero to L − 1, and s a natural size at each index. A memory vector belongs to the product of the sets I(s(r)). At index r a generator G(r) on blocks paired with the active coordinate has nonnegative off-diagonal rates and zero row sums. The rate from x to y multiplied by exp(−E(x)) equals the reverse rate multiplied by exp(−E(y)), using the generator's energy E.

For real times t, K(s,G,t,r) uses the matrix exponential of t(r) times the local rate matrix on the block and coordinate r. Its entries vanish when any other memory coordinate changes. Stochastic means that all entries are nonnegative and each row sums to one.

**Theorem 1.1 (A local transition preserves mass on the entire memory).**

$$(\forall r \in I\left(L\right),\; 1 \le s\left(r\right)) \Rightarrow \left((\forall r \in I\left(L\right),\; 0 \le t\left(r\right)) \Rightarrow \left(\forall r \in I\left(L\right),\; Stochastic\left(K\left(s, G, t, r\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/OneBitTransport.liftedKernel_stochastic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a fixed incoming state, every possible local output has exactly one extension that leaves all inactive coordinates unchanged. The joint row therefore sums to the local row sum, and every entry is either zero or a nonnegative local probability.

Now let X be any finite state set, S any set of stages, and P and E real transition weights and energies indexed by stages. For stage r define T(r,V,x) as the sum over y of P(r,x,y) times (E(r,y) − E(r,x) + V(y)), with the entire gain and continuation inside the product. For n stages listed by f on I(n), take real values V(i,x) for every natural i. Write Next(i) for i + 1, and Row(V,i) for the function x ↦ V(i,x). Fold(f,V,n,x) applies these backward updates from the last stage to the first, starting with Row(V,n), and evaluates the result at x.

**Theorem 1.2 (Local continuation bounds compose without normalized rows).**

$$(\forall i \in I\left(n\right),\; \forall x \in X,\; \forall y \in X,\; 0 \le P\left(f\left(i\right), x, y\right)) \Rightarrow \left((\forall i \in I\left(n\right),\; \forall x \in X,\; V\left(i, x\right) \le T\left(f\left(i\right), Row\left(V, Next\left(i\right)\right), x\right)) \Rightarrow \left(\forall x \in X,\; V\left(0, x\right) \le Fold\left(f, V, n, x\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/OneBitTransport.bellman_le_foldr_ofFn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For zero stages both sides equal the terminal value. Each update preserves pointwise order because every transition weight used by the stage is nonnegative. Apply this fact to the induction bound for the remaining stages and then use the first local inequality.

Let B be a finite set of blocks with decidable equality, R a finite set of memory states and S any set of stages. Write X = B × R for the joint states. Fix any finite ordered list rs of stages, possibly empty. Each stage r has a real transition weight P(r,x,y) and a real energy E(r,x). Write M(r,x) for the sum of P(r,x,y) over all y in X. Nonnegative weights with M(r,x) = 1 give the probabilities of the possible destinations from x.

A transition from x to y pays work E(r,y) − E(r,x). Given a continuation value V, the backward update at x sums P(r,x,y) times (E(r,y) − E(r,x) + V(y)) over y. Fix a real memory penalty p. Start with V(b,v) = −p(v) and apply these updates from the last stage to the first. Write F(b,v) for the resulting value.

For any real memory weights a, write N(a) for their sum and Q(a) for the sum of a(v)p(v) over v in R. Fix initial weights u and arbitrary real block functions L and g, representing a baseline and an additional gain. Write C(b,v) = L(b) − p(v) + g(b).

For every natural number J, including zero, let T(J) be the set of tapes t indexed by 0 through J − 1 with entries in B. Write A(t) for the sum of L(t(j)) over these positions plus the sum of g(t(j)). Starting with memory weights u and zero work, load each block, run rs in order and sum out the outgoing block while retaining the memory distribution. Write W(t) for the accumulated expected work.

**Theorem 1.3 (A lower bound for every finite tape).**

$$(\forall r \in S,\; \forall x \in X,\; \forall y \in X,\; 0 \le P\left(r, x, y\right)) \Rightarrow \left((\forall r \in S,\; \forall x \in X,\; M\left(r, x\right) = 1) \Rightarrow \left((\forall v \in R,\; 0 \le u\left(v\right)) \Rightarrow \left(N\left(u\right) = 1 \Rightarrow \left((\forall v \in R,\; 0 \le p\left(v\right)) \Rightarrow \left(Q\left(u\right) = 0 \Rightarrow \left((\forall b \in B,\; \forall v \in R,\; C\left(b, v\right) \le F\left(b, v\right)) \Rightarrow \left(\forall J \in \mathbb{N},\; \forall t \in T\left(J\right),\; A\left(t\right) \le W\left(t\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/OneBitTransport.work_from_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative transition probabilities with unit row sums preserve probability distributions. Loading a fixed block and summing out the outgoing block also preserve total probability.

Suppose a block b changes the memory distribution from a to a′ and adds expected work w. Exchanging finite sums shows that the average of F(b,v) under a equals w − Q(a′). Averaging the assumed row inequality therefore gives w ≥ L(b) + g(b) + Q(a′) − Q(a).

Across consecutive blocks, each intermediate expected penalty cancels. The initial penalty has expectation zero and the final one has nonnegative expectation. Discarding the latter gives the claimed lower bound.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/OneBitTransport.bellman_le_foldr_ofFn`
- Truth anchor: `D5/S3/StatisticalMechanics/OneBitTransport.liftedKernel_stochastic`
- Truth anchor: `D5/S3/StatisticalMechanics/OneBitTransport.work_from_rows`
- Dependency: [D5/S3/StatisticalMechanics/OneBitImprovement](OneBitImprovement.md)
