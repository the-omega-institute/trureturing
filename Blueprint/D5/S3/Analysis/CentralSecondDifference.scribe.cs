using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class CentralSecondDifferenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nonnegative tent integral for the Hankel form of normalized inverse-power differences.",
        H("Hankel forms from central inverse-power differences"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("central-difference-hankel-integral"),
                DeclarationHandle.Create("D5/S3/Analysis/CentralSecondDifference.hankel_integral"),
                H("Central second differences give a nonnegative Hankel form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a centered interval with half-width h contained in the positive half-line. For degree k, use the central second difference of the inverse power of degree k+1, divided by (k+1)(k+2). This is the kth moment of the tent weight times the inverse cube under the reciprocal map.")),
                    Paragraph(Text("For any finite real coefficient family, the quadratic form of these moments equals the integral of the squared polynomial in the reciprocal variable against the same nonnegative weight. The finite sums pass through the integral because all powers are continuous on the closed interval. Zero width gives zero.")),
                    Paragraph(Text("The radiation calculation applies this identity at each translated mass stencil, then sums the forms with the positive stencil strengths. [Radiation experiment](https://github.com/the-omega-institute/trureturing-experiments/blob/d26dde4e98d75aef73fa79b3ade855367103fb23/experiments/quantum-geometry/radiation-out-vacuum/README.md#translated-stencils-cancel-six-orders)"))),
                DescribeRole.Theorem)), []));
}
