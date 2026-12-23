using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.EqualWeightDesign;

internal sealed class EqualWeightDesignContinuousRoundingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Topology/EqualWeightDesign/ContinuousRounding.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Continuous rounding along paths with a fixed tuple size and uniform error.",
        H("Equal Weight Design Continuous Rounding"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("equalweightdesigncontinuousrounding-continuous-rounding"),
                DeclarationHandle.Create(Prefix + "continuous_rounding"),
                H("continuous_rounding"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let m paths in a subset Y of a real normed space join a common base b in Y to endpoints yᵢ, with every point of Y of norm at most B. Let the m continuous nonnegative coefficients tᵢ(x) have total R − m at every parameter x. Clamped path evaluations give a continuous map F. For each x, the value F(x) is a sum of exactly R points of Y and lies within 4mB of the affine sum Rb + Σᵢ tᵢ(x)(yᵢ − b)."))),
                DescribeRole.Theorem))));
}
