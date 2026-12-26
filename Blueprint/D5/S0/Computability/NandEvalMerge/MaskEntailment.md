# What the conflict mask certifies

## Abstract

For a cut of at most six wires, none in the class of a constant, with the constants in distinct classes, two class words agree outside the conflict mask exactly when every valuation consistent with the cone gives their classes the same value; kernel-checked examples show that each hypothesis is needed.

Fix a state s of the NAND evaluation-merge checker, a cut and a cone. A valuation beta assigns a truth value to every class representative. It is consistent with the cone when beta(find(0)) = false, beta(find(1)) = true, and beta(find(g)) = not(beta(find(a)) and beta(find(b))) for every cone gate g defined as NAND(a,b). Consistency speaks only about classes and does not mention input assignments.

The seeded table sigma0 is the one used by evalMerge: the class of 0 holds the all-zero word, the class of 1 the all-ones word, and the class of the k-th cut wire the word whose bit m is bit k of m. The conflict-mask evaluation of the cone from sigma0 and the empty mask returns class words sigma and a mask d.

**Theorem 1.1 (The verdict outside the mask is consistent entailment).**

Lean statement: `D5/S0/Computability/NandEvalMerge/MaskEntailment.mask_entailment`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/NandEvalMerge/MaskEntailment.mask_entailment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the cut has at most six wires, no cut wire lies in the class of 0 or in the class of 1, and find(0) differs from find(1). If the conflict-mask evaluation of the cone from sigma0 returns sigma and d, and sigma holds the words wx at x and wy at y, then (wx xor wy) and not d is the zero word if and only if beta(x) = beta(y) for every valuation beta consistent with the cone. The cut classes need not be pairwise distinct.

From a row to a valuation: a class word, once written, is never changed, and the mask only grows. At a row m outside d every cone gate therefore satisfies the NAND relation at bit m between the final words, and reading bit m of every class word gives a consistent valuation. If wx and wy differ at such a row, that valuation separates x and y.

From a valuation to a row: a consistent valuation beta spells a row m on the cut classes, and m is below 64 because the cut has at most six wires. Along the cone, bit m of every class word equals beta of its class and bit m of the mask stays zero, by the seeded cone invariant of the kernel for the relation bit m of w = beta(x) and the single lane m. Hence wx and wy agree at row m, and that row is outside d.

No hypothesis can be dropped: the module has one kernel-checked example for each, and these examples are not registered theorems. With seven cut wires the seventh cut class receives the zero word, like the class of 0, but a consistent valuation separates the two. With the cut [0] and the gate 3 = NAND(0,0), the words of 3 and 1 differ although every consistent valuation gives 3 the value true; the cut [1] with 3 = NAND(1,1) fails in the same way. If 1 points to 0 in the parent table, no valuation is consistent, yet two class words differ. These examples are about arbitrary tables. For a call that evalMerge accepts on a well-formed state, evalMerge itself checks the cut length and that no cut wire lies in the class of a constant. On a well-formed state find(0) also differs from find(1), since run_sound for the empty run gives wires of one class equal values and the semantics theorem gives 0 and 1 different values; this consequence is not stated as a separate theorem.

**Theorem 1.2 (The single-write rule is the empty-mask case).**

Lean statement: `D5/S0/Computability/NandEvalMerge/MaskEntailment.strict_iff_empty_mask`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/NandEvalMerge/MaskEntailment.strict_iff_empty_mask` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every state, cone, start table sigma and result r, the single-write evaluation from sigma and the empty mask returns r if and only if the conflict-mask evaluation from sigma and the empty mask returns r and the mask of r is empty. A conflict adds a nonzero difference word to the mask, and the mask never loses a bit, so an empty final mask means that no conflict occurred.

## References

- Truth anchor: `D5/S0/Computability/NandEvalMerge/MaskEntailment.mask_entailment`
- Truth anchor: `D5/S0/Computability/NandEvalMerge/MaskEntailment.strict_iff_empty_mask`
- Dependency: [D5/S0/Computability/NandEvalMerge/Kernel](Kernel.md)
