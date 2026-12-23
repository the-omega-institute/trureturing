using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class PencilMatchingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilMatching.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Disjointness pairs the members of two ten-block pencils.",
        H("A perfect matching between pencils"),
        Blocks(
            Describe.Lean(DescribeId.Create("pencil-matching"),
                DeclarationHandle.Create(Prefix + "pencil_matching"),
                H("Unique partners in both directions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix a block in one pencil. The opposite traces on it are pairwise disjoint "
                    + "and each contains at most one point. Their union has nine points, so exactly "
                    + "nine of the ten opposite blocks meet the fixed block. This leaves a unique "
                    + "disjoint partner. Exchanging the pencils gives uniqueness in both directions."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
