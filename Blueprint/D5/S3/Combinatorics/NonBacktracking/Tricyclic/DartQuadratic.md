# From rational coefficients to the real dart formula

## Abstract

The certified core coefficients are the rational form of the expanded-chain numerator. Each dart length is its corresponding edge length.

**Theorem 1.1 (Doubled edge lengths).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.sum_dartLength`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.sum_dartLength` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The total dart length is twice the total edge length.

**Theorem 1.2 (Exact resistance quadratic).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.quadratic_eq_dart_resistance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.quadratic_eq_dart_resistance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The rational W equals the sum of squared edge lengths plus half the double dart-interaction sum.

**Theorem 1.3 (Cast of the inverse).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.inverseWitness_cast_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.inverseWitness_cast_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Casting the certified right-inverse equation gives the real inverse.

**Theorem 1.4 (Cast of the fundamental system).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.fundamental_cast`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.fundamental_cast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The rational fundamental matrix casts to I−Q+J over the reals.

**Theorem 1.5 (Censored-mean numerator).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.quadratic_eq_real_dart_numerator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.quadratic_eq_real_dart_numerator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Subtracting half the total dart length gives the real binomial-plus-interaction numerator of the expanded first-hit mean.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.fundamental_cast`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.inverseWitness_cast_eq`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.quadratic_eq_dart_resistance`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.quadratic_eq_real_dart_numerator`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.sum_dartLength`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core](Core.md)
