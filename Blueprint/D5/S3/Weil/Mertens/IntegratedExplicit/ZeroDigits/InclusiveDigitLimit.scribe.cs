using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class InclusiveDigitLimitDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/InclusiveDigitLimit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inclusive zero counts at their asymptotic scales", H("Inclusive zero counts at their asymptotic scales"),
        Blocks(
            Describe.Lean(DescribeId.Create("inclusive-zero-digit-count-eq-measure"),
                DeclarationHandle.Create(Module + ".inclusiveZeroDigitCount_eq_measure"),
                H("Inclusive zero digit count eq measure"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The inclusive digit count equals the measure of the digit set intersected with the closed decimal prefix."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("inclusive-zero-digit-normalizations"),
                DeclarationHandle.Create(Module + ".inclusive_zero_digit_normalizations"),
                H("Inclusive zero digit normalizations"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The centered inclusive numerator divided by 10^K tends to M_d/(2π). The inclusive total divided by K times 10^K tends to log(10)/(2π). The cutoff atom is controlled by the radius-zero closed-window bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("inclusive-zero-digit-limit"),
                DeclarationHandle.Create(Module + ".inclusive_zero_digit_limit"),
                H("Inclusive zero digit limit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The quotient of the two normalized sequences gives the inclusive leading-digit limit for a kernel with the stated support and moment properties."))),
                DescribeRole.Theorem))));
}
