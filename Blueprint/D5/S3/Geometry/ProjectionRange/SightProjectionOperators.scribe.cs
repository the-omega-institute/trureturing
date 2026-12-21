using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProjectionRange;

internal sealed class SightProjectionOperatorsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The longitudinal and transverse matrices for a finite coordinate frame.",
        H("Sightline Projectors"),
        Blocks(
            Describe.Lean(DescribeId.Create("sightline-split"),
                DeclarationHandle.Create(
                    "D5/S3/Geometry/ProjectionRange/SightProjectionOperators.sightline_split"),
                H("Complementary sightline projectors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let v be a vector on a finite coordinate set with decidable "
                        + "equality over a field. L is its outer product divided by the sum of "
                        + "its coordinate squares, and P is the identity minus L. "
                        + "The columns of P are the existing projected coordinate axes.")),
                    Paragraph(Text("L and P are symmetric and idempotent. Their products in both "
                        + "orders vanish, and their sum is the identity. If the square sum "
                        + "vanishes, L is zero. The ranks of L and P are zero and the coordinate "
                        + "count in that case. Otherwise their ranks are one and the coordinate "
                        + "count minus one. Their traces are the corresponding elements "
                        + "of the field.")),
                    Paragraph(Text("For a nonzero square sum, the range of L and the kernel of "
                        + "P are both the line spanned by v. Rank-nullity gives the screen rank. "
                        + "The longitudinal diagonal entries sum to one, and trace is additive."))),
                DescribeRole.Theorem))));
}
