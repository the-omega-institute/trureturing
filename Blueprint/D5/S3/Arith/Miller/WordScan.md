# Powering and single-base Miller residue testing

## Abstract

Powering and single-base Miller residue testing

**Definition 1.1 (A short-circuit square scan).**

Lean statement: `D5/S3/Arith/Miller/WordScan.code`

*Formalization.* `D5/S3/Arith/Miller/WordScan.code` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The fifteen instructions begin at address twenty and exit at address thirty-five. Register three contains the current residue, eight the natural-number target, nine the remaining comparison count, and ten the output bit. The scan compares before squaring and omits the square after its last failed comparison.

**Definition 1.2 (The earliest matching residue).**

Lean statement: `D5/S3/Arith/Miller/WordScan.firstHit`

*Formalization.* `D5/S3/Arith/Miller/WordScan.firstHit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The initial natural number v is compared literally, and subsequent residues are obtained by squaring modulo n. In the execution theorem v is below n. The function returns the least index below k whose residue equals t, or none if all k comparisons fail. An empty scan has no match. Equality here is equality of natural numbers: a target at least n is not normalized modulo n.

**Definition 1.3 (Exact scan time).**

Lean statement: `D5/S3/Arith/Miller/WordScan.scanCost`

*Formalization.* `D5/S3/Arith/Miller/WordScan.scanCost` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An empty scan takes two instructions. A first match at index j takes 8 + 11j instructions. A nonempty scan with no match takes 11k - 3. Each continuing failure costs eleven instructions; either terminal comparison costs six, in addition to the two setup instructions.

**Definition 1.4 (The preserved caller state).**

Lean statement: `D5/S3/Arith/Miller/WordScan.Frame`

*Formalization.* `D5/S3/Arith/Miller/WordScan.Frame` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The combined block preserves both tapes and every memory cell outside registers two, three, four, five, seven, nine and ten. No word bound is imposed on those untouched caller cells.

**Theorem 1.5 (Exact execution of the composed blocks).**

Lean statement: `D5/S3/Arith/Miller/WordScan.power_scan_runs`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Miller/WordScan.power_scan_runs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any seven-instruction prefix and any continuation, take n at least two, reduced accumulator y and base x, fitting exponent e and target t, and a comparison count k at most two to the word length w. Assume w is at least twice the binary size of n, the power-block entry conditions, and registers eight and nine equal t and k. Set v = y times x to the e modulo n, let h be its first matching index, and let d be that index or k - 1 when absent. The combined machine reaches address thirty-five after 9 size(e) + 4 countTrue(bits(e)) + 1 + scanCost(k,h) instructions.

The final exponent register is zero; register ten is the hit bit and is one exactly when some j below k satisfies v^(2^j) % n = t as natural numbers. Register three contains v to the power two to the d modulo n. Register nine is k - d on a hit and zero otherwise. The result also characterizes the returned index as the earliest match and preserves the caller frame.

The positive-count loop uses the invariant with exact time 6 + 11d. The product of a residue with itself fits because it is below n squared. The sum of the two truncated differences fits because at most one is nonzero. The boundary k = two to the w is meaningful for arbitrary natural-number memory contents, although it is not a fitting input word.

For a Miller round, the target is n - 1 and the exponent is the odd part of n - 1. This block handles the successive minus-one comparisons. The initial-one branch is supplied by the single-base test below. Primality correctness still needs exponent decomposition, base enumeration and a sufficient bound on the bases.

**Definition 1.6 (A complete single-base residue test).**

Lean statement: `D5/S3/Arith/Miller/WordScan.testCode`

*Formalization.* `D5/S3/Arith/Miller/WordScan.testCode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The thirty-two instructions start at address seven and exit at address thirty-nine. After modular powering, division of one by the residue detects precisely residue one, including the natural-division convention one divided by zero equals zero. That branch sets the output bit and skips the square scan. Otherwise the scan begins at address twenty-four; all its internal labels are shifted by four.

**Theorem 1.7 (Single-base correctness and exact execution time).**

Lean statement: `D5/S3/Arith/Miller/WordScan.power_test_runs`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Miller/WordScan.power_test_runs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any seven-instruction prefix and continuation, assume n is at least two, x is below n, e is below two to the word length w, and w is at least twice the binary size of n. The initial state satisfies the power-block conditions with accumulator one; register eight is n - 1 and register nine is k, where k is at most two to the w. Put v = x^e % n, h = firstHit(n,n-1,k,v), and P = 9 size(e) + 4 countTrue(bits(e)) + 1. The machine exits at address thirty-nine after T = P + 4 when v equals one, and T = P + 2 + scanCost(k,h) otherwise.

Register two is zero. Register ten is exactly one on the initial-one branch, and exactly the indicator that h is present otherwise. Thus the output is one precisely when v equals one or some j below k has v^(2^j) % n = n - 1. Both tapes and the caller frame are preserved. In all cases T is at most 9 size(e) + 4 countTrue(bits(e)) + max(5,11k).

The scan induction allows its entry address to vary and supplies the address-twenty-four scan directly. The earliest-hit characterization gives scanCost(k,h) + 3 at most max(5,11k). Zero scans are allowed, as is the raw-memory counter k equal to two to the w. Reloading the same natural counter through a bounded-word instruction stores k modulo two to the w; preserving its literal value therefore requires k strictly below that bound. The theorem does not assert that passing a single base implies primality.

## References

- Truth anchor: `D5/S3/Arith/Miller/WordScan.Frame`
- Truth anchor: `D5/S3/Arith/Miller/WordScan.code`
- Truth anchor: `D5/S3/Arith/Miller/WordScan.firstHit`
- Truth anchor: `D5/S3/Arith/Miller/WordScan.power_scan_runs`
- Truth anchor: `D5/S3/Arith/Miller/WordScan.power_test_runs`
- Truth anchor: `D5/S3/Arith/Miller/WordScan.scanCost`
- Truth anchor: `D5/S3/Arith/Miller/WordScan.testCode`
- Dependency: [D5/S3/Arith/Miller/WordPower](WordPower.md)
