---
bibkey: braeken2005anfaddition
authors: An Braeken, Igor Semaev
year: 2005
title: "The ANF of the Composition of Addition and Multiplication mod 2^n with a Boolean Function"
doi: 10.1007/11502760_8
url: https://doi.org/10.1007/11502760_8
claim: "The algebraic normal form of each output bit of addition of a constant modulo 2^n is given in closed form; the algebraic degree of these component functions follows from it."
strata_touched:
  - D5/S1/Digit/ConstantAdditionDegree
license: citation-only
triage: anchor
---

# Braeken and Semaev, the ANF of addition of a constant modulo 2^n

Fast Software Encryption 2005, Lecture Notes in Computer Science 3557, pages
112–125. Theorem 1 with Remark 1 gives the closed algebraic normal form of the
component functions of x ↦ x + c modulo 2^n. The degree of these functions
follows from that normal form; the paper does not state the degree formula.

The abstract of S. M. Dehnavi et al., Cryptographic Properties of Addition
Modulo 2^n, IACR ePrint 2016/181, says that the paper obtains the algebraic
degrees of the component functions of modular addition with a constant; the
paper itself was not opened. The equivalence between vanishing (d+1)-fold
differences and degree at most d is the classical derivative criterion,
usually credited to X. Lai (1994); that source was not opened.

The module ConstantAdditionDegree states the result in difference form: the
exact order of vanishing of the iterated XOR differences of each output bit
and of the whole map, and the top cube of an output bit along the unit vectors
from the 2-adic valuation of c up to the bit. The difference form is not
stated in the source read. The proof in the module does not use the algebraic
normal form: it multiplies a vanishing order by a coordinate bit through the
carry recursion and evaluates the top cube by induction. No novelty is claimed.

## Verified locator

- DOI: 10.1007/11502760_8
- URL: https://doi.org/10.1007/11502760_8
- Scope: Fast Software Encryption 2005, LNCS 3557, pp. 112–125; Theorem 1 and Remark 1.
