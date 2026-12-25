using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class DevelopedChartSaturationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Open developed chart from exact saturated fibers",
        H("Open developed chart from exact saturated fibers"), Blocks(
            Describe.Lean(DescribeId.Create("saturated-developed-chart"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedChartSaturation.saturated_development_homeo"),
                H("A saturated local development gives an open chart of the ambient quotient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given an open saturated subset, an actual quotient development and exact equality of fibers, the ambient image is open and homeomorphic to the developed target. The geometric supplier of those hypotheses remains separate."))), DescribeRole.Theorem))));
}
