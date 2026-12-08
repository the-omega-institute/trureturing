using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics;

internal sealed class DyadicObstructionDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026dyadicharmonics");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A dyadic moment cancellation requires at least twice as many rational phases",
        H("A dyadic moment cancellation requires at least twice as many rational phases"),
        Blocks(Describe.Lean(
            DescribeId.Create("dyadic-rational-support-lower"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/DyadicObstruction.lower"),
            H("A dyadic moment cancellation requires at least twice as many rational phases"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text("Consider a probability law on distinct rational unit-circle phases. If its first m positive complex moments vanish and m is a power of two, the law has at least twice m support points."))),
            DescribeRole.Theorem))));
}
