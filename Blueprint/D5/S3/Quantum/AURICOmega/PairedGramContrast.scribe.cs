using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class PairedGramContrastDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How do mutual readings constrain the contrast between two pairs?",
        H("Rational Gram contrasts between two pairs"),
        Blocks(Describe.Lean(DescribeId.Create("attainable-paired-contrast"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/AURICOmega/PairedGramContrast.exists_paired_contrast_iff"),
            H("Exact range of the mixed contrast"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Within each pair, the equal and opposite weights give "
                    + "the interval from −1 to 1 for its mutual reading. The weights "
                    + "(t, −t, 1, −1) then give a quadratic in t whose discriminant "
                    + "bounds the square of the mixed contrast by 4(1 − r)(1 − s).")),
                Paragraph(Text("Choose the four cross readings d/4, −d/4, −d/4, d/4. "
                    + "The pair sums contribute nonnegative squares and the remaining "
                    + "binary form is positive semidefinite by the contrast bound. "
                    + "This realizes the entire stated range with rational readings."))),
            DescribeRole.Theorem)),
        []));
}
