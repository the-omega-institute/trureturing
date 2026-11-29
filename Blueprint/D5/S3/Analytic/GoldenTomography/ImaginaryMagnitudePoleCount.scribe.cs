using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class ImaginaryMagnitudePoleCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Scalar imaginary-axis magnitudes can agree for one and two active poles.",
        H("Scalar magnitude and active pole count"),
        Blocks(Describe.Lean(
            DescribeId.Create("imaginary-magnitude-pole-count-obstruction"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/ImaginaryMagnitudePoleCount."
                + "imaginary_magnitude_pole_count_obstruction"),
            H("An imaginary-axis magnitude sweep can conceal a second active pole"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Both responses have real poles, zero visible term and total residue one "
                + "sixteenth. Multiplying the single-pole response by the ratio of the "
                + "reflected linear factors preserves the squared magnitude on the "
                + "imaginary axis and adds a pole with positive residue."))),
            DescribeRole.Theorem))));
}
