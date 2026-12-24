using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RankFiveProjectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The greatest rank-five projection probability for real five-by-five flat product states is nineteen twenty-fifths.",
        H("Sharp rank-five projection probability"),
        Blocks(Describe.Lean(
            DescribeId.Create("real-flat-product-rank-five-projection"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RankFiveProjection." +
                "sharp_normalized_flat_five_by_five_projection"),
            H("The attained maximum"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let B be a real positive semidefinite operator of trace one on real five-by-five tensors. " +
                    "Its quadratic form on each real product is the product of squared norms divided by 25. " +
                    "Over all such B and all rank-five orthogonal projectors P, " +
                    "the attained maximum of the trace of PB is 19/25.")),
                Paragraph(Text(
                    "Apply the sharp leading-five bound to 25B. In an eigenbasis, the diagonal entries of P " +
                    "lie in the unit interval and sum to five. The projection onto five leading eigenvectors " +
                    "of the octonion example attains the bound."))),
            DescribeRole.Theorem))));
}
