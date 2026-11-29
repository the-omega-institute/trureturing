using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class NormalizedSchurResponseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace normalization can conceal poles of a two-port Schur response.",
        H("Frequency-dependent scaling of diagonal responses"),
        Blocks(Describe.Lean(
            DescribeId.Create("normalized-schur-reading-obstruction"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/NormalizedSchurResponse."
                + "normalized_schur_reading_obstruction"),
            H("The normalized sweep and one absolute reading coincide"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Above the poles both responses have positive trace, and a common scalar relates "
                + "their two diagonal entries. Normalization cancels that scalar. At frequency one "
                + "it equals one. At frequency two the first trace exceeds the second by two over "
                + "nine hundred forty-five."))),
            DescribeRole.Theorem))));
}
