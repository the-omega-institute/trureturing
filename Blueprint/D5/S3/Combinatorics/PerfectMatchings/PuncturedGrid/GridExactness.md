# Binary face potentials and even primal edge sets

## Abstract

Face boundaries with the exterior set to zero identify restricted potential spaces with even edge spaces on complementary labels.

**Definition 1.1 (Potential at a dual vertex).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.faceValue`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.faceValue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A potential on bounded faces extends to all dual vertices by assigning zero to the exterior and keeping its given value at each bounded face.

**Definition 1.2 (Boundary of a face potential).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.faceBoundary`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.faceBoundary` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This linear map over the field with two elements sends a bounded-face potential to the edge-label function that sums its extended values at the two dual endpoints.

**Theorem 1.3 (Face boundary at one edge).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.faceBoundary_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.faceBoundary_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each bounded-face potential and black edge label, its boundary value is the sum in the field with two elements of the two dual endpoint values supplied by faceValue.

**Definition 1.4 (Divergence of edge coefficients).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.primalDivergence`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.primalDivergence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Over the field with two elements, this linear map sends a function on black labels to the sum of its incident coefficients at each primal vertex.

**Theorem 1.5 (Divergence at one vertex).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.primalDivergence_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.primalDivergence_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every binary edge function and primal vertex v, sum over all black labels. Each of a label's two endpoints contributes the edge coefficient when it equals v and contributes zero otherwise.

**Definition 1.6 (Extension by zero on black labels).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.extendBlack`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.extendBlack` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite set T of black labels, this linear map extends a finitely supported binary function on the subtype of labels in T to the full type of black labels by assigning zero outside T.

**Theorem 1.7 (Zero extension on a retained label).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.extendBlack_apply_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.extendBlack_apply_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finitely supported binary function on T and any black label in T, evaluating its zero extension gives the function's value at the corresponding element of the subtype.

**Theorem 1.8 (Zero extension outside the retained labels).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.extendBlack_apply_notMem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.extendBlack_apply_notMem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finitely supported binary function on T and any black label outside T, its zero extension evaluates to zero.

**Definition 1.9 (Divergence from a chosen set of labels).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.restrictedPrimalDivergence`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.restrictedPrimalDivergence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Extend a finitely supported binary edge assignment on T by zero to all black labels and then apply primalDivergence.

**Definition 1.10 (Potentials with zero boundary on selected labels).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.FacePotentialKernel`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.FacePotentialKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite set S of black labels, take the kernel of the face-boundary map restricted to S. The potential is on the full bounded-face rectangle and extends by zero at the exterior.

**Definition 1.11 (Even primal edge space on retained labels).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.EvenEdgesOn`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.EvenEdgesOn` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite set T of black labels, this is the kernel of restrictedPrimalDivergence on T. A binary edge assignment belongs to it when every primal vertex has even incident sum.

**Theorem 1.12 (Membership in the restricted face kernel).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.mem_facePotentialKernel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.mem_facePotentialKernel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A bounded-face potential belongs to FacePotentialKernel S exactly when its face boundary is zero at every black label in S.

**Theorem 1.13 (Equal dimensions on complementary labels).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.finrank_facePotentialKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.finrank_facePotentialKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite set S of black labels, the dimension of FacePotentialKernel S equals the dimension of EvenEdgesOn on the complement of S, both over the field with two elements. Taking the face boundary and restricting it to the complement realizes the correspondence.

**Definition 1.14 (Face potential kernel with a grounded hole).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.HoleFacePotentialKernel`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.HoleFacePotentialKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite set S of black labels and a bounded face z, take the kernel of evaluation at z on FacePotentialKernel S.

**Theorem 1.15 (Membership in the grounded face kernel).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.mem_holeFacePotentialKernel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.mem_holeFacePotentialKernel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a potential already in FacePotentialKernel S, membership in HoleFacePotentialKernel S z is equivalent to its value at z being zero.

**Theorem 1.16 (Dimension cost of grounding a face).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.finrank_holeFacePotentialKernel_add_one_of_exists_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.finrank_holeFacePotentialKernel_add_one_of_exists_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If some potential in FacePotentialKernel S has nonzero value at z, the dimension of HoleFacePotentialKernel S z plus one equals the dimension of FacePotentialKernel S over the field with two elements.

**Theorem 1.17 (A supported dual bijection makes hole evaluation nonzero).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.exists_facePotentialKernel_ne_zero_of_dual_tail_bijection`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.exists_facePotentialKernel_ne_zero_of_dual_tail_bijection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose a bijection from the subtype of labels in S onto the bounded faces other than z sends each label to one of its two dual endpoints. Then some potential in FacePotentialKernel S is nonzero at z. The proof follows the selected edges from each assigned face toward its opposite endpoint and uses the indicator of reaching z.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.EvenEdgesOn`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.FacePotentialKernel`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.HoleFacePotentialKernel`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.exists_facePotentialKernel_ne_zero_of_dual_tail_bijection`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.extendBlack`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.extendBlack_apply_mem`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.extendBlack_apply_notMem`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.faceBoundary`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.faceBoundary_apply`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.faceValue`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.finrank_facePotentialKernel`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.finrank_holeFacePotentialKernel_add_one_of_exists_ne_zero`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.mem_facePotentialKernel_iff`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.mem_holeFacePotentialKernel_iff`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.primalDivergence`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.primalDivergence_apply`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.restrictedPrimalDivergence`
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding](GridEncoding.md)
