using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne;

internal sealed class TribonacciAnalyticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict cone ordering of run products",
        H("Strict cone ordering of run products"), Blocks(
            Describe.Lean(DescribeId.Create("tribonacci-analytic-support"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Analytic.strict_root_products"),
                H("Strict cone ordering of run products"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For distinct nonempty paired finite run lists satisfying the ordered parameter relation, the associated product has a strictly smaller positive root. The weak comparison also allows a limiting parameter box and is used at the certificate boundaries."))), DescribeRole.Theorem))));
}
