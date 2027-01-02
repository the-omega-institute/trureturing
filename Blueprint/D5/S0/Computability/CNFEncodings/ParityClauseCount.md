# Clause Count for CNF Encodings of Parity

## Abstract

Auxiliary variables shorten the conjunctive normal form of the parity of n bits exactly from n = 5 on.

**Theorem 1.1 (A flip that makes the function true is seen by one clause).**

$$\begin{aligned}\forall n\in \mathbb{N}, \forall f:\{\operatorname{true},\operatorname{false}\}^{n}\to \{\operatorname{true},\operatorname{false}\}, \forall F: \operatorname{Encodes}(F, f) \implies\\\forall x\in \{\operatorname{true},\operatorname{false}\}^{n}, \forall i<n: (f(x)=\operatorname{false} \land f(\operatorname{flip}(x, i))=\operatorname{true}) \implies\\\exists C\in F, (\exists l\in C, \operatorname{var}(l)=i) \land\\(\forall l\in C, \operatorname{var}(l)<n \implies x(\operatorname{var}(l))=\neg \operatorname{pos}(l))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/CNFEncodings/ParityClauseCount.exists_clause_of_flip` (`✓ std3`). ∎

*Citation.* Gregory Emdin, Alexander S. Kulikov, Ivan Mihajlin, Nikita Slezkin (2022). *CNF Encodings of Parity*. DOI: [10.4230/LIPIcs.MFCS.2022.47](https://doi.org/10.4230/LIPIcs.MFCS.2022.47). URL: <https://arxiv.org/abs/2203.01082>.

*Commentary.*

A literal l has a variable var(l), which is a natural number, and a sign pos(l). A clause is a finite list of literals, read as their disjunction, and a CNF is a finite list of clauses, read as their conjunction. Assignments give a bit to every natural number. Encodes(F, f) means: for every word x of n bits, f(x) is true if and only if some assignment a with a(i) = x(i) for all i < n satisfies F. The variables with index at least n are auxiliary, and their number is not restricted. The word flip(x, i) is x with bit i changed.

The last part of the formula says that every literal of C on an input variable is false under x. So C restricts x on all its input variables, and i is one of them.

Take an assignment a that satisfies F and extends flip(x, i), and change its value at variable i. The new assignment extends x, so it does not satisfy F, and some clause C is false under it. Under a the same clause is true. A literal of C that is true under a must be on variable i, because nothing else has changed.

This is the notion of a critical clause of Emdin, Kulikov, Mihajlin and Slezkin (CNF Encodings of Parity, section 3), stated here for an arbitrary f and from the side where f is false.

**Theorem 1.2 (A lower bound for any number of auxiliary variables).**

$$\begin{aligned}\forall n\in \mathbb{N}, \forall f:\{\operatorname{true},\operatorname{false}\}^{n}\to \{\operatorname{true},\operatorname{false}\}, \forall F:\\(f=\operatorname{parity} \lor f=\neg \operatorname{parity}) \land \operatorname{Encodes}(F, f) \implies n\cdot 2^{n-1}\le \lvert F\rvert\cdot \max(n, 2^{n-2})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/CNFEncodings/ParityClauseCount.mul_two_pow_le_length_mul_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here |F| is the number of clauses, and parity(x) is true if and only if the number of true bits of x is even. The differences in the exponents are truncated at zero.

For n ≥ 1 the function f is false at 2ⁿ⁻¹ words, and every flip of such a word makes it true. This gives n·2ⁿ⁻¹ pairs of a word and a bit, and the preceding theorem assigns a clause to each of them. Consider a clause whose literals use t distinct input variables. It can only serve words in which those t bits are fixed, and only those t bits. If t < n, flipping a free bit exchanges the words where f is true and the words where f is false, so there are at most 2ⁿ⁻ᵗ⁻¹ suitable words, and t·2ⁿ⁻ᵗ⁻¹ ≤ 2ⁿ⁻² because t ≤ 2ᵗ⁻¹ for t ≥ 1. If t = n there is at most one word and at most n pairs.

The count per clause follows section 3.1 of Emdin, Kulikov, Mihajlin and Slezkin, where the bound is t·2ⁿ⁻ᵗ pairs; the additional factor 1/2 comes from the free bit. For n ≥ 4 the result reads |F| ≥ 2n. Their bound |F| ≥ 3n - 9 is larger from n = 10 on.

**Theorem 1.3 (The chain encoding).**

$$\begin{aligned}\forall n\ge 3, \forall f:\{\operatorname{true},\operatorname{false}\}^{n}\to \{\operatorname{true},\operatorname{false}\}: (f=\operatorname{parity} \lor f=\neg \operatorname{parity}) \implies\\\exists F, \operatorname{Encodes}(F, f) \land \lvert F\rvert=4(n-2) \land\\\forall C\in F, (\lvert C\rvert=3 \land \forall l\in C, \operatorname{var}(l)<2n-3)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/CNFEncodings/ParityClauseCount.exists_encodes_length_eq` (`✓ std3`). ∎

*Citation.* Gregory Emdin, Alexander S. Kulikov, Ivan Mihajlin, Nikita Slezkin (2022). *CNF Encodings of Parity*. DOI: [10.4230/LIPIcs.MFCS.2022.47](https://doi.org/10.4230/LIPIcs.MFCS.2022.47). URL: <https://arxiv.org/abs/2203.01082>.

*Commentary.*

Here |C| is the number of literals of the clause C. Every variable that occurs is smaller than 2n - 3, so besides the n input variables there are at most n - 3 auxiliary ones.

The encoding uses n - 3 auxiliary variables. Each one carries the sum modulo two of the bits read so far: the first is x₀ + x₁, and each later one is the previous one plus the next bit. The last constraint says that the last carried bit plus the last two input bits has the required value. These are n - 2 constraints on three variables each, and one such constraint is expressed by four clauses. For n = 3 there is one constraint and no auxiliary variable.

By induction on the number of auxiliary variables, every satisfying assignment gives the whole sum its required value, and every input word with the required sum extends to a satisfying assignment.

This is the construction of equation (1) in section 1.1 of Emdin, Kulikov, Mihajlin and Slezkin, with blocks of sizes 2, 1, …, 1, 2. The paper states at most 4n clauses, for n - 1 auxiliary variables. The exact count 4(n - 2), the width three and the bound on the variables are worked out here.

The condition n ≥ 3 cannot be dropped: for n = 2 the number 4(n - 2) is zero, and the empty formula does not encode the parity of two bits.

**Theorem 1.4 (Auxiliary variables help exactly from five bits on).**

$$\begin{aligned}\forall n\ge 1, \forall f:\{\operatorname{true},\operatorname{false}\}^{n}\to \{\operatorname{true},\operatorname{false}\}: (f=\operatorname{parity} \lor f=\neg \operatorname{parity}) \implies\\((\forall F, \operatorname{Encodes}(F, f) \implies 2^{n-1}\le \lvert F\rvert) \iff n\le 4)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/CNFEncodings/ParityClauseCount.two_pow_le_length_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≤ 4 the lower bound above gives |F| ≥ 2ⁿ⁻¹: the maximum of n and 2ⁿ⁻² is then n. For n ≥ 5 the chain encoding has 4(n - 2) clauses, which is fewer than 2ⁿ⁻¹.

Without auxiliary variables 2ⁿ⁻¹ clauses are necessary and sufficient for every n ≥ 1: one clause with n literals for each word at which the function is false. This is Lemma 2 of the cited paper and is not part of the Lean statement. It shows that the number 2ⁿ⁻¹ in the theorem is attained for n ≤ 4.

The condition n ≥ 1 is needed: for n = 0 the parity is constantly true and the empty formula encodes it.

## References

- Truth anchor: `D5/S0/Computability/CNFEncodings/ParityClauseCount.exists_clause_of_flip`
- Truth anchor: `D5/S0/Computability/CNFEncodings/ParityClauseCount.exists_encodes_length_eq`
- Truth anchor: `D5/S0/Computability/CNFEncodings/ParityClauseCount.mul_two_pow_le_length_mul_max`
- Truth anchor: `D5/S0/Computability/CNFEncodings/ParityClauseCount.two_pow_le_length_iff`
