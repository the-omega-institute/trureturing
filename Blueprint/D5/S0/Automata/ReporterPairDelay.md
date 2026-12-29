# How many bits distinguish two histories?

## Abstract

For nonconstant clocks, the longest phase agreement determines the worst pairwise delay.

A binary pattern w is observed against a periodic schedule A with outputs in Y. After a history of length t and j new input bits, the jth observation is A(t + j) if w is a suffix of the history followed by those j bits and blank otherwise. Times j range from one through the continuation length. An empty pattern always matches. Occurrences may overlap.

Two histories are distinguishable when some finite input gives different observation lists. Delays(w,A,blank) contains zero and the least distinguishing input length for each distinguishable pair. The input may depend on the pair. IsGreatest(S,n) means that n belongs to S and bounds every element of S from above. Word denotes all finite binary words. Subtraction on natural numbers stops at zero.

RotationLengths(A) contains n exactly when there exist natural starting indices a and b, possibly zero, that give A(a + i) equal to A(b + i) for all i below n and unequal values at i equal to n. Shifts that agree forever contribute nothing. The positive period q need not be minimal. Write mod(i,q) for the remainder of i upon division by q.

**Theorem 1.1 (Constant active schedule).**

$$\forall Y \in \operatorname{Type},\; \forall w \in Word,\; \forall A \in (\mathbb{N} \to Y),\; \forall blank \in Y,\; (\forall i \in \mathbb{N},\; A\left(i + 1\right) = A\left(i\right)) \Rightarrow \left((\exists n \in \mathbb{N},\; A\left(n\right) \ne blank) \Rightarrow IsGreatest\left(Delays\left(w, A, blank\right), length\left(w\right) - 1\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ReporterPairDelay.constant_delay` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After length(w) bits, every match is determined entirely by the continuation. The schedule is constant, so earlier observations alone matter. For a pattern of length at least two the forced prefix theorem applied to the tail obtained by deleting the first bit gives two histories separated precisely by words starting with that tail. Shorter patterns give delay zero.

**Theorem 1.2 (Nonconstant periodic schedule).**

$$\forall Y \in \operatorname{Type},\; \forall w \in Word,\; \forall A \in (\mathbb{N} \to Y),\; \forall blank \in Y,\; \forall q \in \mathbb{N},\; 2 \le q \Rightarrow \left((\forall i \in \mathbb{N},\; A\left(i + q\right) = A\left(i\right)) \Rightarrow \left((\exists a \in \mathbb{N},\; \exists b \in \mathbb{N},\; A\left(a\right) \ne A\left(b\right)) \Rightarrow (\exists C \in \mathbb{N},\; (IsGreatest\left(RotationLengths\left(A\right), C\right) \land (C \le q - 2 \land IsGreatest\left(Delays\left(w, A, blank\right), max\left(1, length\left(w\right)\right) + C\right))))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ReporterPairDelay.periodic_delay` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If two phases agree on q minus one entries, their final entries agree too because a full period has the same symbol counts at every phase. Periodicity then forces agreement forever. Nonconstancy supplies a mismatch, so a largest finite agreement C exists. Write D for the larger of one and the pattern length. At each time from D through D plus C choose an input of that length ending in w to reveal the corresponding schedule entry. Equality on every input through that length therefore forces the two shifts to agree from D onward, since any later first mismatch would exceed C. Earlier observations can be checked on shorter prefixes. Conversely, align a maximizing pair of phases a and b at time D using histories of lengths a + Dq − D and b + Dq − D. Periodicity gives A(a + Dq + i) equal to A(a + i) and likewise for b. For a nonempty pattern fill both histories with the bit opposite the first bit of w. Before time D any match must start in a history with the wrong bit, so both observations are blank. For the empty pattern there are no earlier observations. From D through D + C − 1 matches depend only on the input and the schedule values agree. The first disagreement is exposed by an input of length D plus C ending in w, and no shorter input distinguishes the two histories.

**Theorem 1.3 (One nonblank residue).**

$$\forall Y \in \operatorname{Type},\; \forall w \in Word,\; \forall A \in (\mathbb{N} \to Y),\; \forall blank \in Y,\; \forall q \in \mathbb{N},\; \forall r \in \mathbb{N},\; 2 \le q \Rightarrow \left(r < q \Rightarrow \left((\forall i \in \mathbb{N},\; A\left(i + q\right) = A\left(i\right)) \Rightarrow \left((\forall n \in \mathbb{N},\; (A\left(n\right) \ne blank \Leftrightarrow mod\left(n, q\right) = r)) \Rightarrow (IsGreatest\left(RotationLengths\left(A\right), q - 2\right) \land IsGreatest\left(Delays\left(w, A, blank\right), max\left(1, length\left(w\right)\right) + (q - 2)\right))\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ReporterPairDelay.single_marker_delay` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start at r + 1 and r + 2. At offset q − 2 the second shift sees residue r while the first sees its cyclic predecessor, even for q equal to two. The shifts agree for q minus two blank entries before only one sees the marker. The general cap gives the rotation maximum. The same pairwise argument therefore gives the claimed delay.

## References

- Truth anchor: `D5/S0/Automata/ReporterPairDelay.constant_delay`
- Truth anchor: `D5/S0/Automata/ReporterPairDelay.periodic_delay`
- Truth anchor: `D5/S0/Automata/ReporterPairDelay.single_marker_delay`
- Dependency: [D5/S0/Automata/ReporterTestSuite](ReporterTestSuite.md)
