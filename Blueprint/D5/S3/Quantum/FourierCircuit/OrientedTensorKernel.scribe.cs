using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class OrientedTensorKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three distinct paired anchors construct an invertible cofactor transport when the literal tensor rows span at most three dimensions. Directed raw wedge checks certify the supplied scalar family, and the determinant-normalized Gram gives the quadratic readout.",
        H("Constructive projective transport from literal paired tensor anchors"),
        Blocks(
            Describe.Lean(DescribeId.Create("cofactor-invertible"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.signed_cofactor_invertible"),
                H("The actual three-anchor signed cofactor has nonzero determinant"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For three pairs with all pairwise source wedges and all pairwise companion wedges nonzero, their literal tensor-row signed cofactors form a nonzero bilinear annihilator with nonzero two-by-two determinant. The mixed anchor row contracts the cofactors to a nonzero product of four actual wedges."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rank-three-cofactor-transport"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.rank_three_cofactor_transport"),
                H("Rank at most three supplies the actual invertible projective map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal tensor rows of the three paired anchors are independent by mixed wedge contractions. If the span of the entire row family has dimension at most three, those anchor rows span it. For every nonzero source vector the corresponding companion is a scalar multiple of its image under the invertible transport derived from the anchor cofactors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raw-phase-wedge-ratios"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.raw_phase_of_wedge_ratios"),
                H("Raw wedge ratios force unit moduli across the family"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose each companion is a supplied scalar times its source vector transported by the same map, and the scalar at anchor r has unit modulus. The raw squared companion wedge must equal a common nonzero real factor e times the raw squared source wedge on p → r, q → r, and p → q. Each other index i, including an index that repeats an anchor ray, needs one tested edge i → j to an anchor j. Every tested source wedge must be nonzero. Then every scalar has squared modulus one and e equals the squared modulus of the transport determinant, which gives invertibility."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-metric-readout"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_readout"),
                H("Exact quadratic readout of the normalized metric"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized metric evaluated on a source vector is the sum of the squared moduli of the two transported coordinates divided by the determinant magnitude. The equality uses Lean's total division. The determinant and positivity theorem assumes an invertible transport."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-metric-actual"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.normalized_metric_actual"),
                H("The actual normalized transport Gram is positive with determinant one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit Hermitian coefficients describe the Gram of the invertible transport divided by its determinant magnitude. Its determinant is one and the quadratic readout is strictly positive on every nonzero source vector."))), DescribeRole.Theorem),
            new DocumentBlock.Section(H("Reverse rank implication and scale"), Blocks(
                Paragraph(Text(
                    "Wenlin Zhang (AlyciaBHZ) gives the oriented cofactor construction, the written converse, and the raw amplitude check in #42117. Loning supplies the family rank-to-transport theorem and explicit abstract Hermitian Gram in #45699. "
                    + "[Author](https://github.com/AlyciaBHZ) · [Original submission and written argument](https://github.com/the-omega-institute/trureturing/pull/42117) "
                    + "· [Author commit](https://github.com/the-omega-institute/trureturing/commit/c180bc503c6d8f265bea154348c56bf0475e5e73) "
                    + "· [Original source head](https://github.com/the-omega-institute/trureturing/tree/bef09d8e3b76408c789fda1e660ed14ab5e5ec34) "
                    + "· [Delivery](https://github.com/the-omega-institute/trureturing/pull/45699) "
                    + "· [Delivered Lean](https://github.com/the-omega-institute/trureturing/blob/05a6dd5b8a244da99435c9811f3c32ec959f2261/D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.lean)")),
                Paragraph(Text(
                    "In the original coordinates, the signed cofactor matrix K gives `T = J Kᵀ`, with J the alternating matrix with rows (0, −1) and (1, 0). "
                    + "Lean checks `wedge(Tu, w) = −bil(K, u, w)` and `wedge(Tu, Tv) = det(T) wedge(u, v)`. For nonzero u and invertible T, `exact_projective_consumer` identifies zero bilinear pairing with w being a scalar multiple of Tu in both directions. "
                    + "[Signed and pointwise identities](https://github.com/the-omega-institute/trureturing/blob/05a6dd5b8a244da99435c9811f3c32ec959f2261/D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.lean#L114-L174)")),
                Paragraph(Text(
                    "The written reverse implication starts with a common invertible T and literal pairs with `wᵢ = λᵢ T uᵢ`, under the same three-anchor distinctness on both sides. Applying T⁻¹ on the companion factor sends every tensor row to `λᵢ (uᵢ ⊗ uᵢ)` in the three-dimensional symmetric square. The three anchor rows span that space, so the original row span has rank three. "
                    + "The written uniqueness claim concerns the common projective transport on the same paired rays up to a nonzero scalar. For complex T, rescaling by a nonzero c multiplies both `‖Tu‖²` and `|det T|` by `|c|²`, yielding the same normalized quadratic readout in the fixed source coordinates. "
                    + "The original Lean declaration `normalized_readout_invariant` checks the scalar cancellation `(m*q)/(m*n) = q/n` for nonzero real m. "
                    + "The family-level reverse implication, uniqueness up to scale, and the transport and basis change needed to identify the same normalized readout remain written scope, open as Lean endpoints here. "
                    + "[Written scope](https://github.com/the-omega-institute/trureturing/pull/42117) "
                    + "· [Scalar cancellation](https://github.com/the-omega-institute/trureturing/blob/bef09d8e3b76408c789fda1e660ed14ab5e5ec34/D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.lean#L215-L220)")))),
            new DocumentBlock.Section(H("Doubling a fourth companion"), Blocks(
                Paragraph(Text(
                    "Start with a four-pair family satisfying the raw edge conditions above and double only the fourth companion wₛ. The fourth tensor row doubles, so the row span and its annihilator are unchanged. The three anchors still give the same signed cofactor and still fix e. "
                    + "For any tested edge s → j with nonzero source wedge, the companion wedge doubles and its squared modulus is multiplied by four. Its ratio is now 4e, so the raw amplitude check rejects this projectively compatible family because e is nonzero. "
                    + "[Original example](https://github.com/the-omega-institute/trureturing/pull/42117) "
                    + "· [Squared-wedge identity](https://github.com/the-omega-institute/trureturing/blob/05a6dd5b8a244da99435c9811f3c32ec959f2261/D5/S3/Quantum/FourierCircuit/OrientedTensorKernel.lean#L166-L174)")),
                Paragraph(Text(
                    "The source reports an independent Gaussian-integer replay with 1,400 constructive examples, 8,400 wedge ratios, 1,400 determinant readouts, 1,400 nonprojective negatives, and 1,400 amplitude-only negatives. These counts belong to the original submission's replay. "
                    + "[Source-reported replay](https://github.com/the-omega-institute/trureturing/pull/42117)")))),
            new DocumentBlock.Section(H("Physical orientation and scope"), Blocks(
                Paragraph(Text(
                    "The ordered row is the literal tensor `uᵢ ⊗ wᵢ`. Conjugate the companion only when the physical tensor convention requires it. The explicit `T†T / |det T|` above is the abstract Hermitian Gram in the supplied source coordinates. "
                    + "Applying it to a physical RT instance requires identifying the actual tensor factors and their orientation, and supplying the raw scalar family with its unit-modulus anchor normalization. The physical identification and Gram assembly remain written scope. RT stationarity and general recovery remain open here. "
                    + "[Original scope comment](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7548100283) "
                    + "· [Physical inputs in the delivery](https://github.com/the-omega-institute/trureturing/pull/45699)")),
                Paragraph(Text(
                    "The mixed-row cofactor calculation uses the product-spinor determinant from the oriented four-ray residual. The physical raw Gram guard and normalized qubit pivot are separate results in #45646. Appendix J gives context for the signed orientation readout. Registration for the listed declarations remains open. "
                    + "[Oriented residual #40903](https://github.com/the-omega-institute/trureturing/pull/40903) "
                    + "· [Physical guard #42073](https://github.com/the-omega-institute/trureturing/pull/42073) "
                    + "· [Normalized pivot #42051](https://github.com/the-omega-institute/trureturing/pull/42051) "
                    + "· [Delivery #45646](https://github.com/the-omega-institute/trureturing/pull/45646) "
                    + "· [Quantum Geometry Appendix J](https://github.com/the-omega-institute/trureturing-books/blob/2af95903fbe5a2612f19b35dde095607cf90ab9d/books/quantum-geometry/zh/appendix-j.md#sec-klein64-finite-structure) "
                    + "· [Registration advisories](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7862639507)")))))));
}
