using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics;

internal sealed class SharpSupportDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026dyadicharmonics");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive rational weights attain the prescribed support size",
        H("Positive rational weights attain the prescribed support size"),
        Blocks(Describe.Lean(
            DescribeId.Create("rational-support-attains"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/SharpSupport.attain"),
            H("Positive rational weights attain the prescribed support size"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text("For every positive integer m, the construction gives exactly twice m distinct rational unit phases. The rational weights are positive, sum to one and make the first m complex moments zero."))),
            DescribeRole.Theorem))));
}
