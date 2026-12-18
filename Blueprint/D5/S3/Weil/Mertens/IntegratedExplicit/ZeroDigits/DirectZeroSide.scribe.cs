using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class DirectZeroSideDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/DirectZeroSide";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Direct explicit-formula limit for inclusive zero digits", H("Direct explicit-formula limit for inclusive zero digits"),
        Blocks(
            Paragraph(Text("The frozen classical riemannHypothesis in D5.S3.Zeros.GRH supplies the frequency and reciprocal-square coefficient reductions in the restricted cosine test. The test pairs the integrated explicit formula below the first prime frequency.")),
            Paragraph(Text("The direct prime limit primeLeading_complete_decade_limit uses the same centered complete-decade moment. Its coefficient is -M_d/log(10), so the first-order coefficients are opposites as asked in Hyman, arXiv:2612.00674v1, section 6.1, item 3. Here M_d is ((d+1) log(d+1) - d log(d) - (10/9) log(10))/9.")),
            Describe.Lean(DescribeId.Create("inclusive-analytic-zero-digit-count-eq-measure"),
                DeclarationHandle.Create(Module + ".inclusiveAnalyticZeroDigitCount_eq_measure"),
                H("Inclusive analytic zero digit count eq measure"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The digit count is the measure of the closed prefix intersected with the digit set on the positive analytic-order occurrence type."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-zero-decimal-limit-from-integrated-explicit-formula"),
                DeclarationHandle.Create(Module + ".actual_zero_decimal_limit_from_integrated_explicit_formula"),
                H("Actual zero decimal limit from integrated explicit formula"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For every natural digit from 1 through 9, at T = 10^K the inclusive proportion of positive zero ordinates, centered by 1/9 and multiplied by K, tends to M_d/log(10). The proof specializes the normalized autocorrelation and uses the inclusive occurrence count."))),
                DescribeRole.Theorem))));
}
