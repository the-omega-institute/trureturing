# Exact histograms of literal signed flags

## Abstract

Exact histograms of literal signed flags

**Theorem 1.1 (A restricted multiset component has its prescribed cardinality).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.component_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.component_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The construction preserves the size specified for the category.

**Theorem 1.2 (Each component lies entirely in its stated category).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.component_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.component_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every entry is the value of an element of the actual category fibre.

**Theorem 1.3 (Other categories have zero multiplicity in a component).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.component_count_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.component_count_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Incompatible category labels cannot occur in a component.

**Theorem 1.4 (Filtering an assembled multiset recovers exactly one component).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.combined_filter`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.combined_filter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplicity extensionality and disjoint category labels yield the exact component, not just its size.

**Theorem 1.5 (Forgetting the attached category witness is literal filtering).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.restricted_map`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.restricted_map` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The local restricted multiset maps back to the original filtered multiset.

**Theorem 1.6 (Assembling all restrictions reconstructs the original multiset).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.combined_disassemble`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.combined_disassemble` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the category restrictions counts every original value precisely once.

**Definition 1.7 (Category histograms are equivalent to products of symmetric powers).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.equiv`

*Formalization.* `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.equiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The explicit assembly and restriction are mutually inverse, for arbitrary finite categories.

**Theorem 1.8 (The category histogram has exact product cardinality).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.cardinal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.cardinal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Stars and bars on the actual fibre alphabets gives the product of binomial factors.

**Theorem 1.9 (Literal local category counts are coefficients of the merged polynomial).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Counts are extracted from the original actual flag-fibre generating polynomial.

**Theorem 1.10 (Cap excess counts are supported only at zero).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.cap_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.cap_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The merged local inventory yields eighteen actual cap flags at zero excess.

**Theorem 1.11 (Noncap excess counts have four exact coefficients).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.noncap_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.noncap_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual noncap flag fibres at excess zero, one, two, and five have cardinalities fourteen, eight, sixteen, and eight.

**Theorem 1.12 (Every actual cap flag has zero excess).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.cap_excess_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.cap_excess_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive cardinality of a flag-containing fibre excludes every nonzero excess.

**Theorem 1.13 (Every actual noncap flag belongs to one of four excess levels).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.noncap_excess_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.noncap_excess_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient support exhausts the whole actual noncap alphabet.

**Theorem 1.14 (The five category labels exactly encode cap and excess).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.category_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.category_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The labels are equivalent to the original return type and local mark conditions.

**Theorem 1.15 (The actual five flag fibres have sizes 18, 14, 8, 16, and 8).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.category_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.category_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each category cardinality is extracted from the literal inventory, not assumed.

**Theorem 1.16 (Exact five-factor count for actual signed-flag histograms).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.literal_cardinal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.literal_cardinal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary category multiplicities the five actual alphabet sizes give the five independent binomial factors.

**Theorem 1.17 (Category labels determine actual local excess).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.category_excess`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.category_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original mark excess is exactly the assigned category weight zero, zero, one, two, or five.

**Theorem 1.18 (The cap category is the original physical cap count).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The category filter equals the actual return-type position set.

**Theorem 1.19 (Total excess is the weighted category histogram).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_excess`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The site-level sum equals one times the one-excess count, two times the two-excess count, plus five times the five-excess count.

**Theorem 1.20 (Arbitrary physical pins and excess impose the exact category constraints).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.physical_histogram_constraints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.physical_histogram_constraints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At least two pinned caps justify the literal mark sum; the cap multiplicity is at least the pin count and the weighted excess equals the prescribed excess.

**Theorem 1.21 (Every finite signed-flag multiset is an ordered word histogram).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.wordSym_surj`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.wordSym_surj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The multiset quotient has a list representative and enumerating its actual entries produces the word.

**Theorem 1.22 (Site permutations preserve the actual word multiset).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.wordSym_perm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.wordSym_perm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The list permutation theorem identifies the quotient multiset after reordering.

**Theorem 1.23 (Category counts of a word equal the filtered multiset counts).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.wordSym_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.wordSym_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical list enumeration carries the same filter of positions into the multiset of actual flags.

**Theorem 1.24 (Category counts sum to the total word length).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_sym_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_sym_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exactly one category is assigned to every literal signed flag.

**Theorem 1.25 (Every eligible histogram has a representative at every matching physical mask).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.physical_representation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.physical_representation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Enumerate the actual multiset, permute the cap positions to the prescribed mask, and use the literal owned mark identity, justified by at least two pinned caps.

**Theorem 1.26 (Actual orbit histograms map into their compatible count assignments).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.assign_mapsTo`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.assign_mapsTo` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite assignment stores each category multiplicity with a bound by the total word length.

**Theorem 1.27 (Each compatible count assignment has the five-factor cardinality).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.assigned_fibre_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.assigned_fibre_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An explicit symmetric-power cast and category histogram equivalence count the fibre without altering its actual flag multiplicities.

**Theorem 1.28 (All compatible count vectors partition the exact physical orbit count).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.orbit_partition_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.orbit_partition_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite fibre partition sums the product of all five binomial factors over total length, cap count, and prescribed excess.

**Theorem 1.29 (The physical signed words at each mask give precisely the eligible orbit histograms).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.physical_orbit_image`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.physical_orbit_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Physical necessity and the constructive physical representative prove equality of the finite multiset image, with no missing or extra hypothetical histograms.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.assign_mapsTo`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.assigned_fibre_card`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.cap_coeff`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.cap_excess_zero`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.cardinal`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.category_card`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.category_excess`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.category_iff`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.combined_disassemble`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.combined_filter`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.component_card`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.component_count_zero`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.component_support`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_cap`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_coeff`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_excess`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.count_sym_sum`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.equiv`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.literal_cardinal`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.noncap_coeff`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.noncap_excess_support`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.orbit_partition_card`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.physical_histogram_constraints`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.physical_orbit_image`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.physical_representation`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.restricted_map`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.wordSym_count`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.wordSym_perm`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCategoryHistograms.wordSym_surj`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial](LiteralCapExcessPolynomial.md)
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement](LiteralDecoderRefinement.md)
