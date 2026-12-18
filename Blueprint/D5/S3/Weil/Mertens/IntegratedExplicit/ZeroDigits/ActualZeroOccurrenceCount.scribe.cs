using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class ActualZeroOccurrenceCountDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting measures for the actual zero ordinates", H("Counting measures for the actual zero ordinates"),
        Blocks(
            Describe.Lean(DescribeId.Create("ordinate-measure-closed-bound"),
                DeclarationHandle.Create(Module + ".ordinateMeasure_closed_bound"),
                H("Ordinate measure closed bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Cover the closed endpoint neighborhood by unit windows. The repository local zero-count theorem controls signed occurrences in each window. Closed neighborhoods include boundary atoms."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("positive-ordinate-measure-closed-bound"),
                DeclarationHandle.Create(Module + ".positiveOrdinateMeasure_closed_bound"),
                H("Positive ordinate measure closed bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Restricting to positive ordinates preserves the logarithmic closed-neighborhood bound, including radius zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("positive-ordinate-measure-inclusive-cutoff"),
                DeclarationHandle.Create(Module + ".positiveOrdinateMeasure_inclusive_cutoff"),
                H("Positive ordinate measure inclusive cutoff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The half-open positive prefix and its upper atom give the repository inclusive count. The lowest actual nontrivial ordinate in absolute value exceeds ten."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("centered-ordinate-measure-frequency-kernel"),
                DeclarationHandle.Create(Module + ".centered_ordinateMeasure_frequencyKernel"),
                H("Centered ordinate measure frequency kernel"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The normalized cosine kernel is the unnormalized real transform divided by 2π. The factor of two in the restricted identity gives the coefficient 1/π for the half-line integral."))),
                DescribeRole.Theorem))));
}
