# Vacuum Virasoro words and their grade-three trace

## Abstract

Vacuum Virasoro words and their grade-three trace

Work in a complex state-field vertex algebra F and write L_m for the conformal state's mode at index m+1. The Virasoro commutator uses central charge 48. Source: the c=48 research checkpoint d4bd775d9401ff077706315ede318025a6cf04b7, C48VacuumWordTrace.lean.

**Definition 1.1 (Virasoro word on a state).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendant`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendant` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each integer entry r contributes the Virasoro mode L_{−r} in the ordered product applied to the given state x. The empty list gives x.

**Theorem 1.2 (Modes of the vacuum field).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuum_mode_apply`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuum_mode_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The jth mode of the vacuum field acts on every state as the identity if j=−1 and as zero otherwise.

**Theorem 1.3 (Vacuum specialization).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendant_vacuum_eq_word`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendant_vacuum_eq_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Taking x to be the vacuum gives the vacuum word of C48VacuumWard by recursion on the list.

**Definition 1.4 (Descendant level).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendantLevel`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendantLevel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The level d submodule is the complex span of the words on x with every entry r strictly positive and the entries summing to d.

**Theorem 1.5 (Ordered vacuum word span).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendantLevel_eq_span_ordered`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendantLevel_eq_span_ordered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the Virasoro commutator the vacuum descendant level d equals the span of words with entries greater than one, ordered weakly decreasingly and summing to d. Swapping adjacent negative modes changes a word by a scalar multiple of a shorter word of the same weight. Induction on word length orders the list. A final L₋₁ kills the vacuum.

**Theorem 1.6 (Spanning family of vacuum words).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendantLevel_eq_span_word_family`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendantLevel_eq_span_word_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the Virasoro commutator. A family of lists with entries greater than one and total weight d spans the vacuum descendant level if it covers every weakly decreasing such list.

**Theorem 1.7 (Finite-dimensional descendant level).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.finiteDimensional_descendantLevel`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.finiteDimensional_descendantLevel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer d and state x, the descendant level d is finite dimensional. Positivity bounds word length and each entry by d for every nonempty word, and these bounds put the spanning set inside the image of a finite set of lists.

**Theorem 1.8 (Virasoro action on descendant levels).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.virasoro_mode_mem_descendantLevel`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.virasoro_mode_mem_descendantLevel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the Virasoro commutator, that all strictly positive L_m kill x and that L₀x=h x. Applying L_m to level d descendants of x gives a descendant of level d−m. The commutator moves L_m past the first creation mode and splits the action into the passed-mode, commutator and central terms.

**Theorem 1.9 (Ordinary Borcherds iterate).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.borcherds_iterate_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.borcherds_iterate_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Setting the first index of the Borcherds identity to zero gives the ordinary iterate formula for the jth mode of a_k u acting on x, with the supported signed binomial sum of the two ordered products.

**Theorem 1.10 (Vacuum-word action on descendants).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_mode_mem_descendantLevel`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_mode_mem_descendantLevel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the Virasoro commutator and highest-weight conditions on x, mode j of a vacuum word with index sum w maps descendant level d of x into level d+w−j−1. The iterate formula and Virasoro action put both terms of every summand in the same level.

**Definition 1.11 (Primary zero-mode scalar).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.primaryEigenvalue`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.primaryEigenvalue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The empty vacuum word has scalar one. Prepending index r to a word of sum w multiplies its scalar by (−1)^r(w+3(r−1)).

**Definition 1.12 (Primary zero-mode scalar at weight p).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.primaryEigenvalueAt`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.primaryEigenvalueAt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The empty vacuum word has scalar one. At complex weight p, prepending an index r to a word of sum w multiplies its scalar by (−1)^r(w+p(r−1)).

**Theorem 1.13 (Vacuum-word zero-mode action on a highest-weight vector).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_zero_mode_on_primary_at`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_zero_mode_on_primary_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the Virasoro commutator, translation L₋₁, that positive Virasoro modes kill x, and L₀x=px. A vacuum word of index sum w with all entries greater than one has mode w−1 acting on x by the scalar primaryEigenvalueAt p. Modes with index at least w land in negative descendant levels and vanish. The iterate then reduces to the translation and L₀ terms.

**Theorem 1.14 (Zero mode on a weight-three primary).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_zero_mode_on_primary`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_zero_mode_on_primary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the Virasoro commutator, translation L₋₁, that strictly positive Virasoro modes kill x, and L₀x=3x. For a vacuum word of index sum w with all entries greater than one, mode w−1 acts on x by the integer primary scalar. The descendant action shows that every mode j ≥ w of the word kills x. This vanishing and the highest-weight conditions leave two terms in the iterate recurrence.

**Theorem 1.15 (Grade-three zero-mode trace).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_trace_grade_three`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_trace_grade_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the Virasoro commutator, translation L₋₁ and a complex linear equivalence from P × ℂ onto grade three, with P finite dimensional and coordinates i(p)+aL₋₃1 for a linear map i into weight-three highest-weight states. For a homogeneous vacuum word of weight w with entries greater than one, the trace of its zero mode on grade three is the vacuum diagonal entry in these coordinates plus dim(P) times the primary scalar. Conjugating by the equivalence gives a scalar primary block and the vacuum column. The off-diagonal term has trace zero.

**Theorem 1.16 (Zero mode on the vacuum descendant).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.zero_mode_on_vacuum_descendant`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.zero_mode_on_vacuum_descendant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the conformal state have grade two and u have weight w≥4, with grade one zero and grade zero the vacuum line. Skew symmetry gives u_(w−1)L₋₃1 as (−1)^w times [−(w−1)L_(w−3)u + w T L_(w−2)u], where T is translation. Every further term vanishes by the grading and translation of the vacuum.

**Theorem 1.17 (Vacuum diagonal entry by Ward pairings).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.zero_mode_vacuum_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.zero_mode_vacuum_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume a grade-three equivalence with coordinates i(p)+aL₋₃1, L₃i(p)=0, the Virasoro commutator, translation L₋₁, the grading conditions of the preceding result, and a linear functional γ with γ(1)=1. The vacuum diagonal entry of the zero mode of u is (−1)^w times [−(w−1)γ(L₃L_(w−3)u)/96 + wγ(L₂L_(w−2)u)/24]. Applying L₃ reads the coordinate because L₃L₋₃1=96·1, and commuting L₃ through translation gives the second coefficient.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.borcherds_iterate_zero`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendant`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendantLevel`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendantLevel_eq_span_ordered`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendantLevel_eq_span_word_family`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.descendant_vacuum_eq_word`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.finiteDimensional_descendantLevel`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.primaryEigenvalue`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.primaryEigenvalueAt`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_mode_mem_descendantLevel`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_trace_grade_three`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_zero_mode_on_primary`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuumWord_zero_mode_on_primary_at`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.vacuum_mode_apply`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.virasoro_mode_mem_descendantLevel`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.zero_mode_on_vacuum_descendant`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWordTrace.zero_mode_vacuum_coordinate`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree](C48PrimaryGradeThree.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/SkewSymmetry](SkewSymmetry.md)
