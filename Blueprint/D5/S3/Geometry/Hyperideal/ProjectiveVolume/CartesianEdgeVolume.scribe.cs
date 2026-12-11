using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CartesianEdgeVolumeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cartesian Fermi edge coordinates preserve native volume",
        H("Cartesian Fermi edge coordinates preserve native volume"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-cartesian-edge-sheet-inverse"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.actual_sheet_inverse"),
                H("The positive hyperboloid sheet has a logarithmic axial inverse"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normal coordinates are literal Cartesian components. The chart and its inverse have no division by normal radius, so the axis is included."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cartesian-edge-unit-density"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.actual_gram_det_one"),
                H("The induced Lorentz tangent Gram determinant is identically one"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The checked directional derivatives give the coordinate columns. The axial coefficient exactly cancels the smaller normal-block determinant, so this measure chart remains regular through the edge."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cartesian-edge-density-klein"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.klein_reciprocal_density"),
                H("The Klein conversion gives the reciprocal projective volume density"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Klein axial quotient depends only on the axial parameter. Its derivative times the checked quotient-rule normal-block determinant equals the reciprocal projective density."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cartesian-edge-polar-cut"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.actual_polar_pairing"),
                H("Physical polar planes cut entire normal slices at a constant axial coordinate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Together with the checked normal-rotation identity, this gives the explicit local volume chart once the actual edge star's geometry and seam compatibility have been supplied."))), DescribeRole.Theorem))));
}
