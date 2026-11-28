using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GroupAlgebra;

internal sealed class GroupKernelOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A four-vector test bounds the overlap of products in reversed orders.",
        H("Four-word inequality for bi-invariant group kernels"),
        Blocks(
            Paragraph(Text(
                "Let K be a positive semidefinite kernel on a group G with K(1, 1) = 1 and "
                + "invariance under common left and common right multiplication. For g and h "
                + "in G put q = h⁻¹(gh), t = K(1, g), k = K(gh, hg), and m = K(q, g²). "
                + "The group may be infinite. Positive semidefiniteness tests finitely supported vectors.")),
            Describe.Lean(
                DescribeId.Create("group-kernel-four-word-quadratic"),
                DeclarationHandle.Create(Prefix + "groupKernel_four_word_quadratic"),
                H("Quadratic test with arbitrary weight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The vector (1, −a, a, −1) on (g, g², q, qg) gives "
                    + "0 ≤ 2 + 2a² − 4at − 2t + 4ak − 2a²m. The coefficient ring is "
                    + "a partially ordered commutative ring with trivial star. The weight a "
                    + "is arbitrary, the matrix entries may be signed, and the four words may coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("group-kernel-order-overlap-bound"),
                DeclarationHandle.Create(Prefix + "groupKernel_order_overlap_bound"),
                H("Signed determinant bound for reversed-order overlap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In a linearly ordered commutative ring with strict ordered-ring laws and "
                    + "trivial star, t ≤ 1, m ≤ 1, and (t − k)² ≤ (1 − t)(1 − m). "
                    + "The span of (1, 0, 0, −1) and (0, −1, 1, 0) has quadratic form "
                    + "2(Ax² − 2Bxy + Cy²), where A = 1 − t, B = t − k, and C = 1 − m. "
                    + "Testing the two basis vectors gives A ≥ 0 and C ≥ 0. If C > 0, "
                    + "the test (x, y) = (C, B) gives C(AC − B²) ≥ 0. If C = 0, "
                    + "the test (2B, A + 1) gives −4B² ≥ 0 after canceling the factor 2. "
                    + "Both cases use the ordered-ring laws without division."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Taking a = t − k in the arbitrary-weight test gives (1 + m)(t − k)² + t ≤ 1 "
                + "for signed m. The determinant also gives this bound. For 1 + m ≥ 0, "
                + "multiply the determinant inequality by 1 + m and use "
                + "(1 − t)(1 − m²) ≤ 1 − t. For 1 + m < 0, use t ≤ 1. "
                + "With m ≥ 0 the determinant gives (t − k)² + t ≤ 1.")),
            Paragraph(Text(
                "The five-point table in Quantum Geometry gives t = 3/4, k = 1/8 and equal "
                + "probe readings. With m ≥ 0, the determinant gives (3/4 − k)² ≤ 1/4, "
                + "so k ≥ 1/4 and the five-point readings have no whole-group realization "
                + "with this mixed-entry sign. The hexagonal trace kernel attains equality "
                + "with t = 3/4, k = 1/4 and m = 0. "
                + "https://github.com/the-omega-institute/trureturing-books/blob/"
                + "c98b641c5bbebb8d93011063f854ebf213569785/books/quantum-geometry/en/"
                + "ch29-s03-timeless-gram-causality.md#ex-ch29-global-commutator-check")))));
}
