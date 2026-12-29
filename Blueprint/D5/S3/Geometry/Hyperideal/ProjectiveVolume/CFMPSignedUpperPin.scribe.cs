using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPSignedUpperPinDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPSignedUpperPin", H("Actual signed upper interval pinning"), Blocks(
            Paragraph(Text("The actual monotone upper interval and common-endpoint strict subhomogeneity supply the written signed owner-bound closure and nonlinear maximum principle. This finite native interface does not assert the global analytic forest or maximum-degree-two carrier theorem by itself.")),
            Describe.Lean(DescribeId.Create("upper-opp-selected-strict-anti"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSignedUpperPin.upperOpp_selected_strictAnti"),
                H("Strict opposite selected monotonicity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual selected upper endpoint decreases strictly in the positive opposite selected cosh, with all four transverse coshes fixed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("upper-opp-transverse-mono"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSignedUpperPin.upperOpp_transverse_mono"),
                H("Joint transverse monotonicity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Increasing the four positive transverse coshes cannot decrease the actual upper endpoint."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("upper-opp-transverse-first-strict-mono"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSignedUpperPin.upperOpp_transverse_first_strictMono"),
                H("Strict first transverse monotonicity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Increasing the first positive transverse side, with other coordinates fixed, strictly increases the actual upper endpoint."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-signed-selected-bound"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSignedUpperPin.actual_signed_selected_bound"),
                H("Actual signed selected comparison"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An ordinary shared owner frame obeys the exact upper bound at a lower opposite and upper transverse comparison tuple."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("upper-opp-endpoint-subhomogeneous"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSignedUpperPin.upperOpp_endpoint_subhomogeneous"),
                H("Strict endpoint subhomogeneity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Simultaneously scaling the two transverse sides at one endpoint of the selected target is strictly subhomogeneous in the actual normalized upper expression."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("upper-opp-endpoint-normalized-strict-anti"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSignedUpperPin.upperOpp_endpoint_normalized_strictAnti"),
                H("Normalized endpoint scaling"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The scaled actual selected upper endpoint divided by the scale strictly decreases for scales at least one."))), DescribeRole.Theorem)
        )));
}
