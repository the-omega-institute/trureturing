using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;
internal sealed class DoubleSwapPositiveScaleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive reconstruction for the fixed-signal double swap",
        H("Positive reconstruction for the fixed-signal double swap"), Blocks(
            Describe.Lean(DescribeId.Create("double-swap-positive-fixed-signal-unequal-root"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPositiveScale.chart_unequal"),
                H("A quartic root lifts exactly when both signed deficits are positive"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This consumes the actual squared-overlap deficit in the fixed-signal double-swap chart. The two tests do not divide by a signed overlap difference. The result reconstructs scalar intensities, not a twist or stationary tester."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("double-swap-positive-fixed-signal-equal-root"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPositiveScale.chart_equal"),
                H("The equal-overlap branch has an exact positive filter"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum and difference of the intensities reconstruct the pair once the surviving quadratic root satisfies its sharp inequality. The two orderings coalesce at the equality boundary."))), DescribeRole.Theorem))));
}
