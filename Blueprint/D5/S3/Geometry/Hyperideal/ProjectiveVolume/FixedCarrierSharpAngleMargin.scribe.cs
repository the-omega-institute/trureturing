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
                Blocks(Paragraph(Text("A sparse literal corner cover gives the dual bound and a degree-154 owner caps the floor. The companion theorem gives two native checked integer endpoint allocations and their affine interpolation. This is not a common-length construction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-full-kernel-literal-angle-frontier"), DeclarationHandle.Create("D5.S3.Geometry.Hyperideal.ProjectiveVolume.FixedCarrierSharpAngleMargin.full_turn_optimum_margin"),
                H("The literal primal and dual close the angle-polytope frontier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact packed coefficient readbacks tie both endpoint allocations to every literal owner and corner. Their nonnegative affine interpolation attains the sparse dual. Neither the bound nor the construction assumes shared hyperbolic lengths."))), DescribeRole.Theorem))));
}
