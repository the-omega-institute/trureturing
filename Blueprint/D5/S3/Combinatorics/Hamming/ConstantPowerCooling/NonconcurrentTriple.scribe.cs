using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class NonconcurrentTripleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/NonconcurrentTriple.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Extensions of three nonconcurrent rows.",
        H("Four possible pairs of points"),
        Blocks(
            Describe.Lean(DescribeId.Create("nonconcurrent-bound"),
                DeclarationHandle.Create(Prefix + "nonconcurrent_bound"),
                H("At most four odd-use six-sets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix distinct rows A, B and C with no common point. Their intersections with A give two disjoint pairs. The three added rows cover these four points, so one added row contains two. They must belong to different pairs because any two points lie on just two rows. Each of the four choices determines a fourth row besides A, B and C. Two-row uniqueness determines the rest."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness"))]));
}
