using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPGlobalStiffnessModesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPGlobalStiffnessModes", H("Exact compressed shared-owner stiffness kernels"), Blocks(
            Describe.Lean(DescribeId.Create("rows-kernel"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalStiffnessModes.rows_kernel"),
                H("Four compressed row kernel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The common kernel of the four explicit eight-coordinate rows is exactly the three displayed linear relations."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mode-energy-zero-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalStiffnessModes.modeEnergy_zero_iff"),
                H("Positive weighted hard-mode energy kernel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For four positive real weights, the weighted sum of the squares of the explicit compressed rows vanishes exactly when the three stated kernel relations hold."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("soft-modes-finrank"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalStiffnessModes.softModes_finrank"),
                H("Soft-mode kernel dimension"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicitly defined soft-mode submodule is linearly equivalent to five free real coordinates and has real dimension five. This is the finite compressed kernel computation; the geometric carrier attachment and continuous asymptotic rank law remain separate analytic arguments."))), DescribeRole.Theorem))));
}
