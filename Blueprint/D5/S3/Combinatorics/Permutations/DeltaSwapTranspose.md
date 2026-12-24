# How many delta swaps transpose a bit matrix

## Abstract

Lower bounds for the number of delta swaps that transpose a square bit matrix.

Store an S x S matrix of bits row by row in the cells 0, ..., S*S - 1 of one word, so that the entry in row i and column j has cell i*S + j. A delta swap exchanges many pairs of cells at once, but all pairs have the same distance. On a word it costs a few shifts and masks. How many delta swaps are needed to transpose the matrix, if the distance and the set of pairs may be chosen freely in every step?

**Definition 1.1 (Delta swap).**

$$\forall b\in M, b+d<n,\quad \forall b,c\in M, b\neq c \implies b\neq c+d$$

*Formalization.* `D5/S3/Combinatorics/Permutations/DeltaSwapTranspose.DeltaSwap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A delta swap on n cells consists of a shift d, which is a natural number, and a finite set M of natural numbers, the mask. The two conditions say that both cells of every pair {b, b + d} exist and that no cell belongs to two pairs. An empty mask is allowed. The usual definition also asks for d at least 1. The value d = 0 is harmless, because such a step moves nothing.

**Definition 1.2 (The permutation of a delta swap).**

$$\delta_{d,M}(b)= \begin{cases}b+d &b\in M\\b-d &d\le b \land b-d\in M\\b &\operatorname{otherwise}\end{cases}$$

*Formalization.* `D5/S3/Combinatorics/Permutations/DeltaSwapTranspose.swapPerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The content of the cell b moves to the cell given by this formula. In Lean the formula is the function swapCell. The first two cases exclude each other when d is positive, because the pairs are disjoint. The map is its own inverse, so it exchanges the contents of b and b + d for each b in M.

**Definition 1.3 (The transposition).**

$$T_{S}(iS+j)=jS+i\quad (0\le i,j<S)$$

*Formalization.* `D5/S3/Combinatorics/Permutations/DeltaSwapTranspose.transposition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The content of row i and column j moves to row j and column i. This map is also its own inverse.

**Definition 1.4 (Antidiagonal of a cell).**

$$a_{S}(iS+j)=i+j\quad (0\le j<S)$$

*Formalization.* `D5/S3/Combinatorics/Permutations/DeltaSwapTranspose.antidiagonal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In Lean this is the quotient of the cell number by S plus the remainder.

**Theorem 1.5 (A ternary bound in general and a binary bound along antidiagonals).**

$$\begin{aligned}&\delta_{1}\circ\cdot\cdot\cdot\circ \delta_{k}=T_{S} \implies\\&\quad 2S-1\le 3^{k} \land\\&\quad ((\forall t, 1\le t\le k, \forall b\in M_{t}, a_{S}(b)=a_{S}(b+d_{t})) \implies S\le 2^{k})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/DeltaSwapTranspose.delta_swap_transpose_lower_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here k is any natural number, step t has shift d_t and mask M_t, and delta_t is its permutation of the S*S cells. The hypothesis of the second bound compares the two cells of each pair. Different pairs may lie on different antidiagonals. The bounds hold for every order of the steps, because the list of steps is arbitrary. For S = 1 no swap is needed and both bounds are trivial. In Lean the subtraction is truncated, so S = 0 is allowed as well.

First bound. Step t changes the number of the cell that holds a given bit by 0, d_t or -d_t. So after k steps every bit has been displaced by one of at most 3^k integers, the same integers for all bits. Transposition displaces the bit in row i and column j by (j - i)(S - 1), and for S at least 2 these are 2S - 1 different integers.

Second bound. Let S be at least 2. Now a bit never leaves its antidiagonal. Neighbouring cells of an antidiagonal differ by S - 1, so a step that moves a bit of the antidiagonal h, where h is at most S - 1, has shift e(S - 1) with e at most h, and it changes the row by e. The bit in row 0 and column h must reach row h. Hence, for every h at most S - 1, those of the numbers e_t = floor(d_t/(S - 1)) that are at most h have sum at least h.

Let j(h) be the number of the e_t that are at most h, and let s(h) be their sum. Induction on h shows that s(h) + 1 is at most 2^j(h). Indeed, if m of the e_t are equal to h + 1, then s(h + 1) = s(h) + m(h + 1), and h is at most s(h), so s(h + 1) + 1 is at most (s(h) + 1)(m + 1), which is at most 2^j(h) times 2^m. For h = S - 1 this gives S at most 2^k.

The theorem gives lower bounds only. Knuth, The Art of Computer Programming, Volume 4A, Section 7.1.3, Exercise 54, credits to R. W. Gosper a method that reverses all antidiagonals at once with the shifts 2^a (S - 1), where 0 <= a < ceil(log_2 S). It therefore attains the second bound. Whether the condition on the antidiagonals can be dropped is not settled here. A computer search outside Lean found that S <= 2^k also holds without it for S from 2 to 32. Larger S are undecided here. Exercise 49 of the same section uses the count of displacements to bound the number of delta swaps that reverse a word. The exercises were read in the 2008 draft of that section, Pre-Fascicle 1A.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/DeltaSwapTranspose.DeltaSwap`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DeltaSwapTranspose.antidiagonal`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DeltaSwapTranspose.delta_swap_transpose_lower_bounds`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DeltaSwapTranspose.swapPerm`
- Truth anchor: `D5/S3/Combinatorics/Permutations/DeltaSwapTranspose.transposition`
