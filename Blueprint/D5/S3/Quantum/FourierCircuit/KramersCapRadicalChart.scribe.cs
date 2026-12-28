using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class KramersCapRadicalChartDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "KramersCapRadicalChart", H("Actual direct cap covariance mean radical chart"), Blocks(
            Paragraph(Text("The native module proves the exact positive radical branch for the actual Incident cap mean equation after a nonnegative signed mean-sum choice. It supplies coverage for the direct cap interval parameterization, not a proof that the remaining cap comparison region is empty.")),
            Describe.Lean(DescribeId.Create("cap-radical-positive"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersCapRadicalChart.cap_radical_positive"),
                H("cap radical positive"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact near-real covariance equation with nonnegative signed mean sum selects the positive radical, with no small imaginary covariance divisor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-cap-radical"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersCapRadicalChart.actual_cap_radical"),
                H("actual cap radical"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual Incident mean and covariance gates imply the direct cap parameterization with a single real mean and real covariance magnitude."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cap-lambda-components"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersCapRadicalChart.cap_lambda_components"),
                H("cap lambda components"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal cap cubic phase has the exact direct real and imaginary expressions in its covariance magnitude, signed mean and radical."))), DescribeRole.Theorem))));
}
