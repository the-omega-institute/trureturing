using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class CenteringDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Centering.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The harmonic centering discrepancy has vanishing discrete square mean.",
        H("Vanishing harmonic centering error"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("drift-tendsto-zero"),
                DeclarationHandle.Create(Prefix + "drift_tendsto_zero"),
                H("The harmonic drift tends to zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The sequence r(n)=(H(n)-H(floor(n/2))-log 2)/2 tends to zero as n tends to infinity. The proof compares both harmonic terms with their logarithms and uses n/floor(n/2) tending to two."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("meannorm-tendsto-zero-of-tendsto"),
                DeclarationHandle.Create(Prefix + "meanNorm_tendsto_zero_of_tendsto"),
                H("Pointwise decay implies decay of the square mean"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every real sequence tending to zero has root mean square tending to zero. Apply Cesaro convergence to its squares and then continuity of the square root."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("drift-meannorm-tendsto-zero"),
                DeclarationHandle.Create(Prefix + "drift_meanNorm_tendsto_zero"),
                H("The harmonic drift vanishes in square mean"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The root mean square of the exact harmonic drift tends to zero as the natural sample size tends to infinity."))),
                DescribeRole.Theorem))));
}
