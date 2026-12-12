using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class CentralSecondDifferenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A tent integral for the central second difference.",
        H("Central second differences"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("central-difference-tent"),
                DeclarationHandle.Create("D5/S3/Analysis/CentralSecondDifference.eq_integral_tent"),
                H("The central second difference is a tent integral"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a real function with a continuous second derivative on the closed stencil interval. Its central second difference equals the integral of that derivative times the tent weight. The tent is zero at the outer endpoints and equals the half-width at the center.")),
                    Paragraph(Text("Split the interval at the center and integrate by parts on both sides. The center terms involving the first derivative cancel."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("central-difference-inverse-power"),
                DeclarationHandle.Create("D5/S3/Analysis/CentralSecondDifference.inverse_pow"),
                H("An inverse power has a tent moment representation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a nonnegative integer n, twice differentiating the inverse power of degree n gives n times n plus one times the inverse power of degree n plus two. Assume the closed stencil interval lies on the positive half-line. Applying the tent identity gives the exact coefficient and includes zero width.")),
                    Paragraph(Text("For a positive translated mass stencil, push the tent density times the inverse cube through the reciprocal map. Its moment of degree n minus one gives the normalized inverse-power difference for n at least one. [Radiation experiment](https://github.com/the-omega-institute/trureturing-experiments/blob/07f07870d214f84b1680f66f1a7b43f8a1aeb67a/experiments/quantum-geometry/radiation-out-vacuum/README.md)"))),
                DescribeRole.Theorem)), []));
}
