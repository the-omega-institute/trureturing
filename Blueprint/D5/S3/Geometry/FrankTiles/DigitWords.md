# Balanced ternary and uniform survival

## Abstract

Finite digit words, their residues, and the reverse carry absorption estimate.

**Definition 1.1 (Least-significant-first evaluation).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.ternaryValue`

*Formalization.* `D5/S3/Geometry/FrankTiles/DigitWords.ternaryValue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For a length-T integer vector a, the evaluation is the sum of 3^i a_i over 0 ≤ i < T.

**Theorem 1.2 (Balanced ternary uniqueness).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.balanced_ternary_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/DigitWords.balanced_ternary_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Two vectors of the same length with coordinates in {-1, 0, 1} and equal evaluations coincide. Reduction modulo three fixes the first coordinate, and division by three gives the induction on the tail.

**Definition 1.3 (The residue alphabet).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.Digit`

*Formalization.* `D5/S3/Geometry/FrankTiles/DigitWords.Digit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Digit is Fin 3, consisting of the three residue codes.

**Definition 1.4 (Finite input words).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.Word`

*Formalization.* `D5/S3/Geometry/FrankTiles/DigitWords.Word` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

A word of length T is a function from Fin T to Digit.

**Definition 1.5 (Large digit parameter).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.modulus`

*Formalization.* `D5/S3/Geometry/FrankTiles/DigitWords.modulus` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

M is the integer 3k+1 for natural k.

**Definition 1.6 (Large-digit indicator).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.largeDigit`

*Formalization.* `D5/S3/Geometry/FrankTiles/DigitWords.largeDigit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The large-digit indicator is one at code 1 and zero at the other two codes.

**Definition 1.7 (Negative-digit indicator).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.smallDigit`

*Formalization.* `D5/S3/Geometry/FrankTiles/DigitWords.smallDigit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The small-digit coordinate is minus one at code 2 and zero at the other two codes.

**Definition 1.8 (The three residue digits).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.digitValue`

*Formalization.* `D5/S3/Geometry/FrankTiles/DigitWords.digitValue` (`✓ std3`).

*Citation.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

M = 3k+1. Digit codes 0, 1, 2 have integer values 0, M, -1. The value is M times the large-digit indicator plus the small-digit indicator, which is -1 at code 2 and zero elsewhere.

**Theorem 1.9 (Exact alphabet values).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.digitValue_alphabet`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/DigitWords.digitValue_alphabet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

At codes 0, 1 and 2 the integer values are respectively 0, M and -1 for every natural k.

**Definition 1.10 (Reverse word value).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.wordValue`

*Formalization.* `D5/S3/Geometry/FrankTiles/DigitWords.wordValue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

A length-T word of residue codes is evaluated least-significant-first, using digitValue in ternaryValue.

**Theorem 1.11 (Distinct finite word residues).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.wordValue_mod_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/DigitWords.wordValue_mod_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every k and length T, the word evaluation modulo 3^T is injective. The three digit values have distinct residues modulo three, so equality of the residue determines the leading low-order digit and recursively the remaining word.

**Definition 1.12 (Unique output digit).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.outputDigit`

*Formalization.* `D5/S3/Geometry/FrankTiles/DigitWords.outputDigit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every integer displacement s and input code d, choose the code of the unique digit e for which s + digitValue(k,d) - digitValue(k,e) is divisible by three.

**Definition 1.13 (Reverse displacement update).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.step`

*Formalization.* `D5/S3/Geometry/FrankTiles/DigitWords.step` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The next signed displacement is the integer (s + digitValue(k,d) - digitValue(k,e))/3 with e the selected output code.

**Theorem 1.14 (Residue matching).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.outputDigit_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/DigitWords.outputDigit_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

An output code e is selected exactly when the signed numerator is divisible by three.

**Theorem 1.15 (Exact carry equation).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.step_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/DigitWords.step_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Three times the next displacement equals the initial one plus the input digit value minus the selected output value.

**Theorem 1.16 (Zero is absorbing).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.step_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/DigitWords.step_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Every digit fixes displacement zero under the reverse update.

**Theorem 1.17 (Sign reversal swaps the labels).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.step_neg_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/DigitWords.step_neg_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

If e is selected from s and d, then d is selected from -s and e, and the new displacement is the negative of the original update.

**Theorem 1.18 (Invariant core interval).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.step_stays_in_range`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/DigitWords.step_stays_in_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For integer s between -floor(M/2) and floor(M/2), every reverse step stays in this interval. Divisibility and the extreme digit values give the bound.

**Definition 1.19 (Run a finite reverse word).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.run`

*Formalization.* `D5/S3/Geometry/FrankTiles/DigitWords.run` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The run reads the input word in transition order, returning the terminal displacement and the word of matched output codes. At length zero its displacement is the initial one.

**Theorem 1.20 (Absorption persists).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.run_zero_state`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/DigitWords.run_zero_state` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Starting at zero, every finite reverse word ends at zero.

**Theorem 1.21 (Telescoped displacement).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.run_wordValue_accounting`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/DigitWords.run_wordValue_accounting` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

If a length-T run from s with input w returns (t,v), then s = 3^T t + wordValue(k,v) - wordValue(k,w).

**Theorem 1.22 (Two thirds of admissible words survive).**

Lean statement: `D5/S3/Geometry/FrankTiles/DigitWords.survivingInputs_card_ge`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/DigitWords.survivingInputs_card_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every natural k, positive length T with 3^T ≤ M, and nonzero integer s, at least 2·3^(T-1) input words of length T end at a nonzero displacement.

An absorbing word has s = MA+B where A and B are balanced ternary sums of the output-minus-input large and small digit indicators. The B interval has width 3^T-1, strictly below M. Thus s fixes both evaluations, and balanced ternary uniqueness fixes both vectors. At some coordinate their joint difference is nonzero because s is nonzero. The six nonzero ordered indicator differences are distinct. All absorbing words share one input code at that coordinate, so deleting it injects the absorbing words into words of length T-1. This bounds their count by 3^(T-1).

## References

- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.Digit`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.Word`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.balanced_ternary_unique`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.digitValue`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.digitValue_alphabet`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.largeDigit`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.modulus`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.outputDigit`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.outputDigit_eq_iff`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.run`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.run_wordValue_accounting`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.run_zero_state`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.smallDigit`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.step`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.step_neg_swap`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.step_spec`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.step_stays_in_range`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.step_zero`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.survivingInputs_card_ge`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.ternaryValue`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.wordValue`
- Truth anchor: `D5/S3/Geometry/FrankTiles/DigitWords.wordValue_mod_injective`
