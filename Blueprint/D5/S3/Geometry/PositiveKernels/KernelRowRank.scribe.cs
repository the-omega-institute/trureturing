using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.PositiveKernels;

internal sealed class KernelRowRankDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/PositiveKernels/KernelRowRank.";

    private static DocumentBlock Result(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much of a kernel row does a finite Gram sample determine?",
        H("Full kernel rows from one-point Gram extensions"),
        Blocks(
            Paragraph(Text("Sample n points of a kernel K with coefficients in a field F. Its Gram "
                + "matrix records the values on pairs from that sample. Each selected row is also "
                + "a function on the whole point set. Embed F into a star-ordered field E. Assume "
                + "that adjoining any one point to this sample gives a positive semidefinite Gram "
                + "matrix over E. Empty samples and repeated sample points are allowed.")),
            Result("thm-kernel-row-relations", "mulVec_eq_zero_iff", "Vanishing combinations",
                "When the involution on E is trivial, a coefficient vector in F annihilates "
                + "the sampled Gram matrix exactly when it gives a relation among the complete "
                + "rows. To test the value at one new point, assign that point coefficient zero. "
                + "Positivity promotes vanishing of the quadratic form to a null-vector identity."),
            Result("thm-kernel-row-rank", "rank_eq_finrank_span", "Rank over the coefficient field",
                "The Gram rank over F equals the F-dimension of the span of the complete sampled "
                + "rows. For a general involution, the transpose of the Gram matrix detects the row "
                + "relations. A matrix and its transpose have the same rank."),
            Result("thm-kernel-row-rank-map", "rank_map_eq_finrank_span", "Rank after embedding",
                "Taking the rank over E after embedding the entries gives the same F-dimension. "
                + "Scalar extension preserves the finite dimension of the column space."),
            Result("thm-kernel-row-independence-map", "linearIndependent_iff_rank_map_eq",
                "Independence from the embedded Gram rank",
                "The n selected rows are linearly independent over F exactly when the rank of "
                + "the Gram matrix over E is n. In particular a real Gram rank budget bounds "
                + "the number of independent rational rows."),
            Result("thm-kernel-row-independence", "linearIndependent_iff_rank_eq",
                "Independence from the original Gram rank",
                "The same independence criterion is obtained by taking the Gram rank over F.")),
        []));
}
