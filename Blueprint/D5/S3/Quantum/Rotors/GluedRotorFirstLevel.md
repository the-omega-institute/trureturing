# The first level of glued rotors

## Abstract

The least positive value of a weighted sum of k(k+2) under a parity constraint, and every vector that attains it.

A mode is a vector k of N natural numbers, with N at least 1. Each position i has a real scale a_i > 0, and D is any set of vectors of length N over the integers modulo 2. No linear structure on D is assumed.

**Definition 1.1 (Value of a mode).**

Lean statement: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.energy`

*Formalization.* `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.energy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

E(k) is the sum over all positions i of a_i k_i (k_i + 2).

**Definition 1.2 (Parity pattern).**

Lean statement: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.parity`

*Formalization.* `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.parity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

p(k) is the vector of the residues of the entries of k modulo 2.

**Definition 1.3 (Weight of a pattern).**

Lean statement: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.weight`

*Formalization.* `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

w(v) is the sum of the scales a_i over the positions i with v_i = 1.

**Definition 1.4 (Pattern as a mode).**

Lean statement: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.lift`

*Formalization.* `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.lift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

l(v) is the pattern v read as a vector of natural numbers with entries 0 and 1.

**Definition 1.5 (Smallest scale).**

Lean statement: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.minScale`

*Formalization.* `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.minScale` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

m is the smallest of the scales a_i.

**Definition 1.6 (Positive levels).**

Lean statement: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.positiveLevels`

*Formalization.* `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.positiveLevels` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

W(D) is the set of the positive values E(k) of the modes k with p(k) in D.

**Definition 1.7 (Candidate levels).**

Lean statement: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.candidates`

*Formalization.* `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.candidates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

C(D) consists of 8m, present only when the zero pattern is in D, and of the values 3w(v) for the nonzero v in D.

**Theorem 1.8 (The least positive level and all its minimisers).**

$$\begin{aligned}&\forall k,\quad 3w(p(k)) \le E(k) \land (E(k)=3w(p(k)) \iff k=l(p(k))),\\&\forall k \neq 0,\quad p(k)=0 \Rightarrow 8m \le E(k) \land (E(k)=8m \iff \exists i, a_{i}=m \land k=2\delta_{i}),\\&(\exists e, \operatorname{least}(e, W(D))) \iff D \neq \varnothing,\\&\forall e,\quad \operatorname{least}(e, W(D)) \iff \operatorname{least}(e, C(D)),\\&\forall e,\quad \operatorname{least}(e, W(D)) \Rightarrow \forall k, [p(k) \in D \land E(k)=e \iff\\&\quad (0 \in D \land 8m=e \land \exists i, a_{i}=m \land k=2\delta_{i}) \lor (\exists v \in D, v \neq 0 \land 3w(v)=e \land k=l(v))],\\&\forall e,\quad \operatorname{least}(e, W(D)) \land 0 \in D \Rightarrow \forall v \in D, 2<\lvert v\rvert \Rightarrow e<3w(v)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.glued_first_level` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here e is the least element of a set when it belongs to the set and is at most every element of it. The vector 2δ_i has the entry 2 at position i and 0 elsewhere, and |v| is the number of positions with v_i = 1. The first two lines treat one parity pattern at a time. The other lines compare the patterns in D. The set of positive levels has a least element exactly when D is nonempty, and this element is the least candidate.

An odd number n has n(n + 2) at least 3, with equality only for n = 1. A nonzero even number has n(n + 2) at least 8, with equality only for n = 2. Summing the first bound over the odd positions gives E(k) at least 3w(p(k)). Equality forces every odd entry to be 1 and every even entry to be 0, because all scales are positive.

If all entries are even and some entry k_i is nonzero, that entry alone contributes at least 8a_i, which is at least 8m. Equality forces k_i = 2, a_i = m and all other entries to be 0.

Every candidate is therefore a level, and every positive level is at least some candidate. There are finitely many candidates, so a least one exists when D is nonempty. The equality cases identify the modes that attain it. A pattern with at least three ones has 3w(v) at least 9m, which exceeds 8m, so it never attains the minimum when the zero pattern is allowed.

The hypotheses are needed. If a scale is 0, the corresponding entry of k can change by multiples of 2 without changing E(k), and the equality case of the first line fails. If the zero pattern is not in D, a pattern with many ones can attain the minimum: for D consisting of one nonzero pattern v the least level is 3w(v).

On the unit three-sphere the harmonics of degree k have eigenvalue k(k + 2) for minus the Laplacian (Lehoucq, Weeks, Uzan, Gausmann and Luminet, arXiv:gr-qc/0205009) and are multiplied by (-1)^k under x to -x. When D consists of the patterns orthogonal to a group of sign flips on a product of N such spheres, the numbers E(k) with p(k) in D are therefore the eigenvalues of the sum of the operators -a_i Δ_i on the functions invariant under the group. This spectral reading motivates the constraint and is not formalized here. The theorem is the arithmetic statement above.

## References

- Truth anchor: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.candidates`
- Truth anchor: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.energy`
- Truth anchor: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.glued_first_level`
- Truth anchor: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.lift`
- Truth anchor: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.minScale`
- Truth anchor: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.parity`
- Truth anchor: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.positiveLevels`
- Truth anchor: `D5/S3/Quantum/Rotors/GluedRotorFirstLevel.weight`
