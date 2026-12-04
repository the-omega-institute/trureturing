# Hickerson–Kleber Open Problem 0

## Abstract

A single bounded-height test and a finite integer-divisor recurrence characterize universal zero reductions.

**Definition 1.1 (Full binary trees).**

$$\forall (C: Type), (((\operatorname{Tree}\left(C\right): Type)) \land ((\forall (a: C), ((\operatorname{leaf}\left(a\right): \operatorname{Tree}\left(C\right)))) \land (\forall (l: \operatorname{Tree}\left(C\right)), (\forall (r: \operatorname{Tree}\left(C\right)), ((\operatorname{fork}\left(l, r\right): \operatorname{Tree}\left(C\right)))))))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.Tree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

The inductive grammar has exactly two constructors, a leaf labeled by an element of C and a fork with two ordered children.

**Definition 1.2 (Leaf occurrences).**

$$\forall (C: Type), ((\forall (a: C), (\operatorname{leaves}\left(\operatorname{leaf}\left(a\right)\right) = \operatorname{singleton}\left(a\right))) \land (\forall (l: \operatorname{Tree}\left(C\right)), (\forall (r: \operatorname{Tree}\left(C\right)), (\operatorname{leaves}\left(\operatorname{fork}\left(l, r\right)\right) = \operatorname{leaves}\left(l\right) + \operatorname{leaves}\left(r\right)))))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.leaves` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

The output is a multiset. Addition counts both occurrences of a repeated label.

**Definition 1.3 (Tree height).**

$$\forall (C: Type), ((\forall (a: C), (\operatorname{height}\left(\operatorname{leaf}\left(a\right)\right) = 0)) \land (\forall (l: \operatorname{Tree}\left(C\right)), (\forall (r: \operatorname{Tree}\left(C\right)), (\operatorname{height}\left(\operatorname{fork}\left(l, r\right)\right) = \operatorname{max}\left(\operatorname{height}\left(l\right), \operatorname{height}\left(r\right)\right) + 1))))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.height` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

The height counts edges in a longest path from the root to a leaf.

**Definition 1.4 (Signed integer translations and tree evaluation).**

$$\forall (T: \mathbb{Z}), ((\forall (a: \mathbb{Z}), (\operatorname{value}\left(T, \operatorname{leaf}\left(a\right)\right) = T + a)) \land (\forall (l: \operatorname{Tree}\left(\mathbb{Z}\right)), (\forall (r: \operatorname{Tree}\left(\mathbb{Z}\right)), (\operatorname{value}\left(T, \operatorname{fork}\left(l, r\right)\right) = \operatorname{abs}\left(\operatorname{value}\left(T, l\right)^{2} - \operatorname{value}\left(T, r\right)^{2}\right)))))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.value` (`✓ std3`).

*Citation.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

Leaves have their signed translated value. At a fork take the absolute difference of the squares of the child values.

**Definition 1.5 (One reduction move).**

$$\forall (A: \operatorname{Multiset}\left(\mathbb{Z}\right)), (\forall (B: \operatorname{Multiset}\left(\mathbb{Z}\right)), ((\operatorname{Step}\left(A, B\right)) \Leftrightarrow (\exists (a: \mathbb{Z}), (\exists (b: \mathbb{Z}), (\exists (C: \operatorname{Multiset}\left(\mathbb{Z}\right)), ((A = \operatorname{cons}\left(a, \operatorname{cons}\left(b, C\right)\right)) \land (B = \operatorname{cons}\left(\operatorname{abs}\left(a^{2} - b^{2}\right), C\right))))))))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.Step` (`✓ std3`).

*Citation.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

Two actual occurrences are removed and their result is inserted, including when the values of the occurrences coincide.

**Definition 1.6 (Finite reduction sequence).**

$$\forall (A: \operatorname{Multiset}\left(\mathbb{Z}\right)), (\forall (B: \operatorname{Multiset}\left(\mathbb{Z}\right)), ((\operatorname{Reduces}\left(A, B\right)) \Leftrightarrow (\operatorname{ReflTransGen}\left(Step, A, B\right))))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.Reduces` (`✓ std3`).

*Citation.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

Relation.ReflTransGen denotes reflexive transitive closure. A singleton retains its signed entry.

**Definition 1.7 (The explicit cutoff).**

$$\forall (R: \mathbb{Z}), (\forall (H: \mathbb{N}), (\operatorname{cutoff}\left(R, H\right) = 1 + \left(2 \cdot R\right)^{2^{H - 1}}))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.cutoff` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

The height parameter and exponent subtractions use natural arithmetic.

**Definition 1.8 (A bound on reachable integers).**

$$\forall (T: \mathbb{Z}), (\forall (D: \mathbb{Z}), (\forall (j: \mathbb{N}), (\operatorname{valueBound}\left(T, D, j\right) = \left(T + D\right)^{2^{j}})))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.valueBound` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

The value bound grows by squaring at each level.

**Definition 1.9 (Capacity-constrained integer recurrence).**

$$\forall (A: \operatorname{Multiset}\left(\mathbb{Z}\right)), (\forall (T: \mathbb{Z}), (\forall (D: \mathbb{Z}), (\forall (q: \mathbb{Z}), (\forall (m: \operatorname{Multiset}\left(\mathbb{Z}\right)), (((\operatorname{Table}\left(A, T, D, 0, q, m\right)) \Leftrightarrow ((m \le A) \land ((0 \le q) \land ((q \le \operatorname{valueBound}\left(T, D, 0\right)) \land (\exists (b: \mathbb{Z}), ((m = \operatorname{singleton}\left(b\right)) \land (q = T + b))))))) \land (\forall (j: \mathbb{N}), ((\operatorname{Table}\left(A, T, D, j + 1, q, m\right)) \Leftrightarrow ((m \le A) \land ((0 \le q) \land ((q \le \operatorname{valueBound}\left(T, D, j + 1\right)) \land ((\operatorname{Table}\left(A, T, D, j, q, m\right)) \lor (((q = 0) \land (\exists (u: \mathbb{Z}), ((0 \le u) \land ((u \le \operatorname{valueBound}\left(T, D, j\right)) \land (\exists (M: \operatorname{Multiset}\left(\mathbb{Z}\right)), (\exists (K: \operatorname{Multiset}\left(\mathbb{Z}\right)), ((M + K = m) \land ((\operatorname{Table}\left(A, T, D, j, u, M\right)) \land (\operatorname{Table}\left(A, T, D, j, u, K\right)))))))))) \lor ((0 < q) \land (\exists (d: \mathbb{Z}), (\exists (e: \mathbb{Z}), ((1 \le d) \land ((d \le e) \land ((e \le q) \land ((d \cdot e = q) \land ((\operatorname{mod}\left(d, 2\right) = \operatorname{mod}\left(e, 2\right)) \land (\exists (M: \operatorname{Multiset}\left(\mathbb{Z}\right)), (\exists (K: \operatorname{Multiset}\left(\mathbb{Z}\right)), ((M + K = m) \land ((\operatorname{Table}\left(A, T, D, j, \operatorname{div}\left(e + d, 2\right), M\right)) \land (\operatorname{Table}\left(A, T, D, j, \operatorname{div}\left(e - d, 2\right), K\right))))))))))))))))))))))))))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.Table` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

Multiset order is submultiset inclusion. The zero rule combines two equal attainable values. Positive values use divisor pairs of the same parity; both child occurrences count against capacity. The division and remainder are integer operations.

**Definition 1.10 (Minimum input offset).**

$$\forall (A: \operatorname{Multiset}\left(\mathbb{Z}\right)), ((\neg (A = 0)) \Rightarrow (\operatorname{minOffset}\left(A\right) = \operatorname{min}\left(\operatorname{toFinset}\left(A\right)\right)))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.minOffset` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

The nonempty hypothesis supplies the proof argument to the actual finite-set minimum.

**Definition 1.11 (Diameter of the input).**

$$\forall (A: \operatorname{Multiset}\left(\mathbb{Z}\right)), ((\neg (A = 0)) \Rightarrow (\operatorname{diameter}\left(A\right) = \operatorname{max}\left(\operatorname{toFinset}\left(A\right)\right) - \operatorname{minOffset}\left(A\right)))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.diameter` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

The maximum and minimum are taken over the support of A.

**Definition 1.12 (Normalized multiset).**

$$\forall (A: \operatorname{Multiset}\left(\mathbb{Z}\right)), ((\neg (A = 0)) \Rightarrow (\operatorname{normalize}\left(A\right) = \operatorname{translate}\left(A, 0 - \operatorname{minOffset}\left(A\right)\right)))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.normalize` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

Translate adds its second argument to every occurrence of its first argument, preserving multiplicities.

**Definition 1.13 (The universally zero minimum).**

$$\forall (A: \operatorname{Multiset}\left(\mathbb{Z}\right)), ((\operatorname{AuthorUniversal}\left(A\right)) \Leftrightarrow (\forall (n: \mathbb{Z}), (\operatorname{IsLeast}\left(\operatorname{attainable}\left(\operatorname{translate}\left(A, n\right)\right), 0\right))))$$

*Formalization.* `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.AuthorUniversal` (`✓ std3`).

*Citation.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

Here attainable(M) is exactly the set of signed integers q for which Reduces(M,{q}) holds. IsLeast asserts membership and comparison with every member. The quantifier includes every signed integer n.

**Theorem 1.14 (A one-translate criterion and an arithmetic criterion).**

$$\forall (A: \operatorname{Multiset}\left(\mathbb{Z}\right)), ((\neg (A = 0)) \Rightarrow (((\operatorname{AuthorUniversal}\left(A\right)) \Leftrightarrow ((\operatorname{Even}\left(\operatorname{card}\left(A\right)\right)) \land (\exists (t: \operatorname{Tree}\left(\mathbb{Z}\right)), ((\operatorname{leaves}\left(t\right) = \operatorname{normalize}\left(A\right)) \land ((\operatorname{height}\left(t\right) \le \operatorname{div}\left(\operatorname{card}\left(A\right), 2\right)) \land (\operatorname{value}\left(\operatorname{cutoff}\left(\operatorname{diameter}\left(A\right) + 1, \operatorname{div}\left(\operatorname{card}\left(A\right), 2\right)\right), t\right) = 0)))))) \land ((\operatorname{AuthorUniversal}\left(A\right)) \Leftrightarrow ((\operatorname{Even}\left(\operatorname{card}\left(A\right)\right)) \land (\operatorname{Table}\left(\operatorname{normalize}\left(A\right), \operatorname{cutoff}\left(\operatorname{diameter}\left(A\right) + 1, \operatorname{div}\left(\operatorname{card}\left(A\right), 2\right)\right), \operatorname{diameter}\left(A\right), \operatorname{div}\left(\operatorname{card}\left(A\right), 2\right), 0, \operatorname{normalize}\left(A\right)\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.result` (`✓ std3`). ∎

*Resolves.* `Problems/hickerson-kleber-1999-open-problem-0` (proved) by `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hickerson-kleber-1999-open-problem-0","declaration_gid":"D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Dean Hickerson and Michael Kleber (1999). *Reducing a Set by Subtracting Squares*. URL: <https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html>.

*Commentary.*

Open Problem 0 in Section 4 asks for necessary and sufficient conditions on an arbitrary integer multiset. For a nonempty multiset of size k, write B for its normalization, D for its diameter, H for floor(k/2), and T for 1+(2(D+1)) raised to 2^(H-1). The tested shift of the original input is T minus its minimum. The original authors supply the finite-family polynomial argument. Modulo two the coefficient at exponent 2^i counts leaves at depth i, so a polynomial identity has even leaf counts at every level and height at most H. Nonnegative polynomial majorants bound the coefficients of either signed child comparison below T. Successive removal of constant coefficients then shows that a comparison vanishing at T is identically zero. The divisor recurrence follows by induction on the height allowance, orienting nonnegative child values and factoring their difference of squares. The two equivalences give a finite arithmetic criterion at every cardinality.

## References

- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.AuthorUniversal`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.Reduces`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.Step`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.Table`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.Tree`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.cutoff`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.diameter`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.height`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.leaves`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.minOffset`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.normalize`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.result`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.value`
- Truth anchor: `D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.valueBound`
