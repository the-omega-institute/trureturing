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
                Blocks(Paragraph(Text("Clamp path parameters to obtain continuous sums of exactly R points with uniform error compared to the affine weighted sums."))),
                DescribeRole.Theorem))));
}
