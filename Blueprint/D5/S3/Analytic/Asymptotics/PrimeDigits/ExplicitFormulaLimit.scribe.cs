using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class ExplicitFormulaLimitDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/ExplicitFormulaLimit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First-order inclusive prime-digit limit",
        H("First-order inclusive prime-digit limit"),
        Blocks(
            Describe.Lean(DescribeId.Create("prime-leading-complete-decade-limit"),
                DeclarationHandle.Create(Module + ".primeLeading_complete_decade_limit"),
                H("Prime coefficient for every decimal leading digit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each decimal digit from 1 through 9, use the inclusive prime counts at 10^K. The ratio of the digit count to the total, centered by 1/9 and multiplied by K, tends to -M_d/log(10).")),
                    Paragraph(Text("The prime-counting estimate from the frozen integrated von Mangoldt formula transfers to the digit count by summing endpoint errors on the digit intervals. The frozen riemannHypothesis in D5.S3.Zeros.GRH supplies the critical-line bound used in that estimate. Decimal scaling and the exact centered logarithmic moment determine the first-order term in the reciprocal-log expansion. Normalizing by the total count gives the stated ratio."))),
                DescribeRole.Theorem))));
}
