# Changing the first bit changes the cost of identification

## Abstract

Equal state counts and pairwise delays allow linear or quadratic identification depth.

A binary pattern w and a table A with entries in Y are known. Single(q,p,A,blank) means that A has period q and A(i) differs from blank exactly when i and p are congruent modulo q. After an unknown finite binary history u, input bit j reveals A(length(u) + j) if the word so far ends in w, and blank otherwise. New bits are numbered from one. The empty pattern always matches.

The target is the initial residual, the function taking every continuation to its output list. A successful experiment separates any two histories with different residuals. An adaptive experiment chooses each bit or stops according to earlier observations. A preset experiment fixes one word before any observation. Cost counts input bits. A worst-case bound applies to every actual history. All numbers are natural and subtraction stops at zero.

StateDelay(w,A,blank,s,h) asserts two exact values. The least number of reachable states of any finite Mealy machine giving the required traces is s. The greatest shortest distinguishing length over inequivalent pairs of histories is h, adjoining zero to include the empty case. Each pair may use its own input. DepthLeast(w,A,blank,k) says that the minimum adaptive worst-case cost and the shortest preset length both equal k.

Write replicate(q,false) for q zeros and needle(true,false,q − 1) for a one followed by q minus one zeros. At period four each model has seven states and worst pair delay six. Identifying an unknown initial residual takes six bits for 0000 and seventeen for 1000.

**Theorem 1.1 (Two patterns of length equal to the period).**

$$\forall Y \in \operatorname{Type},\; \forall q \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall A \in (\mathbb{N} \to Y),\; \forall blank \in Y,\; Single\left(q, p, A, blank\right) \Rightarrow \left(2 \le q \Rightarrow (StateDelay\left(replicate\left(q, false\right), A, blank, 2 \cdot q - 1, 2 \cdot q - 2\right) \land (StateDelay\left(needle\left(true, false, q - 1\right), A, blank, 2 \cdot q - 1, 2 \cdot q - 2\right) \land (DepthLeast\left(replicate\left(q, false\right), A, blank, 2 \cdot q - 2\right) \land (DepthLeast\left(needle\left(true, false, q - 1\right), A, blank, q \cdot q + q - 3\right) \land 2 \cdot q - 2 < q \cdot q + q - 3))))\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ReporterSeparation.separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A smaller positive period would move the unique marked residue. Hence the least period is q and the exact state count adds q minus one proper prefix states to the q phases. The worst pair delay adds q minus two to the pattern length for either word. The constant-pattern identification theorem gives that same length bound for the first word. For the second word, stepping by the pattern length keeps the phase fixed, so the orbit size is one. The identification theorem adds q minus two extra bits to q squared minus one. The resulting depth is strictly larger for every q at least two.

## References

- Truth anchor: `D5/S0/Automata/ReporterSeparation.separation`
- Dependency: [D5/S0/Automata/ReporterPairDelay](ReporterPairDelay.md)
- Dependency: [D5/S0/Automata/SingleMarkerDepth](SingleMarkerDepth.md)
