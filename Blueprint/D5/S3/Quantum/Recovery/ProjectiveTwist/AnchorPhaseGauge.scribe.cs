using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class AnchorPhaseGaugeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three anchor triangles determine the locked recovery gauge",
        H("Three anchor triangles determine the locked recovery gauge"), Blocks(
            Describe.Lean(DescribeId.Create("three-rootfree-metric-triangles"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/AnchorPhaseGauge.three_rootfree_metric_triangles"),
                H("Three root-free tests are equivalent to one gauge matching all sixteen entries"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix one reconstructed positive metric with its actual diagonal intensities, strict nonzero edges and matching moduli. Cross-multiplication in an anchor triangle cancels every normalization root. Construct each unit gauge value from the actual anchor-edge ratio. The three oriented tests force every remaining entry simultaneously; the reverse implication follows by canceling the gauge around a triangle. The result does not construct the positive metric or verify RT channel stationarity."))), DescribeRole.Theorem))));
}
