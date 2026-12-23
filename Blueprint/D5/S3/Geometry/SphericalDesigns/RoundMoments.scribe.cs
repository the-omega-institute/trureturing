using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.SphericalDesigns;

internal sealed class RoundMomentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/SphericalDesigns/RoundMoments.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Orthogonal invariance of normalized Euclidean surface measure determines its directional moments through degree four. Probability normalization supplies degree zero in positive dimension.",
        H("Normalized round directional moments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("round-measure-measure-preserving"),
                DeclarationHandle.Create(Prefix + "roundMeasure_measurePreserving"),
                H("Invariance under ambient linear isometries"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every linear isometry equivalence of the ambient Euclidean space restricts to a measure-preserving equivalence of the unit sphere. The radial cone construction transfers invariance from Euclidean volume to surface measure, and normalization preserves the equality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("round-directional-moments-four"),
                DeclarationHandle.Create(Prefix + "round_directional_moments_four"),
                H("The first four moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In positive dimension d, the first and third moments of the inner product with any vector u are zero. The second moment is the squared norm of u divided by d, and the fourth moment is three times the fourth power of its norm divided by d(d+2).")),
                    Paragraph(Text("Reflection gives equal moments for directions of the same norm. The sphere equation determines the second moment. Expanding the fourth powers of the sum and difference of two coordinates gives the mixed square moment, and summing against the sphere equation determines the fourth moment."))),
                DescribeRole.Theorem)),
        []));
}
