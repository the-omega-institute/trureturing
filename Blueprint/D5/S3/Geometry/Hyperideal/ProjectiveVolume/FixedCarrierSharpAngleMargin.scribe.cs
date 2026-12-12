using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class FixedCarrierSharpAngleMarginDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp occurrence-angle slack on the doubled carrier",
        H("Sharp occurrence-angle slack on the doubled carrier"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-sharp-allocated-corner-margin"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/FixedCarrierSharpAngleMargin.literal_upper"),
                H("The literal corner cover bounds the optimum over every allocation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A sparse literal corner cover gives the dual bound and a degree-154 owner caps the floor. Two checked integer endpoint allocations attain the bound by written interpolation; the primal certificate is not native here. This is not a common-length construction."))), DescribeRole.Theorem))));
}
