using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class Klein64SharpRetentionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64SharpRetention.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026klein64sharpretention");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp identification of rational retention by two outputs",
        H("Two outputs identify rational retention"),
        Blocks(
            Result("klein64-two-output-identification", "two_outputs_identify",
                "The two outputs require the prescribed retention",
                "The chosen outputs use separate two-coordinate rational preparations. They are simultaneously attainable precisely at the prescribed positive rational retention, with zero deficits allowed in the test."),
            Result("klein64-prescribed-positive-deficits", "prescribed_outputs_strict",
                "Both preparations have positive deficits",
                "The first and second deficits at the prescribed retention are the squares of twenty thirty-thirds and four fifths."),
            Result("klein64-one-output-infinitely-many", "single_output_infinitely_many",
                "One strictly attainable output leaves infinitely many rational retentions",
                "For a nonzero horizontal coordinate, a rational circle parametrization gives infinitely many compatible retentions. A vertical output has the same deficit for every positive retention."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
