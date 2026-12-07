using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyWindowOperatorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyWindowOperator.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized Cauchy kernel operator on the physical window.",
        H("Strict comparison of physical window norms"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("operator-action"),
                DeclarationHandle.Create(Prefix + "physicalOperator_apply"),
                H("Cauchy integral on the physical window"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For A > 0, the operator on complex L2 of [-A,A] with measure dx/(2*A) acts almost everywhere by integrating the kernel (1-i*(x-y)/2)^(-1) against that measure. Dilation by A transports the unit-window measure and intertwines the two operators."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("strict-comparison"),
                DeclarationHandle.Create(Prefix + "physical_window_operator_strict_comparison"),
                H("Strict comparison for two positive widths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let L(A) be the operator norm on the physical window of half-width A. For every 0 < A < B, (A/B)*L(A) < L(B) < L(A). The inequalities follow from the unit-window estimate because the dilation is a linear isometry of the normalized L2 spaces."))),
                DescribeRole.Theorem))));
}
