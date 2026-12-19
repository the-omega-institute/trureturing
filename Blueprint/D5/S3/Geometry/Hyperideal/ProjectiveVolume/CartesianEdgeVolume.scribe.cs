using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CartesianEdgeVolumeDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef CylindricalChart =
        LibraryNoteRef.Create("D5/L/Convexity/gabaimeyerhoffmilley2001tubes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cartesian Fermi edge coordinates have unit volume density.",
        H("Volume density in Cartesian Fermi coordinates"),
        Blocks(
            Paragraph(Text("Wenlin Zhang supplied the original Cartesian calculation in pull request #42943. The hyperboloid chart sends (z,x,y) to (a cosh z,a sinh z,x,y), where a=√(1+x²+y²).")),
            Describe.Lean(DescribeId.Create("cfmp-cartesian-edge-sheet-inverse"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.future_sheet_parameterization"),
                H("The future unit sheet has an exact axial inverse"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(CylindricalChart),
                Blocks(Paragraph(Text("At any point (T,S,x,y) of Lorentz norm −1 and T>0, the unique axial parameter is log((T+S)/a). Both normal coordinates are literal components, including at x=y=0. The cited boost and rotation supply the underlying cylindrical chart."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cartesian-edge-unit-density"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.actual_gram_det_one"),
                H("The Lorentz tangent Gram determinant is one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The time and axial derivatives along coordinate lines give the tangent columns, together with the literal normal derivatives. Both axial-normal pairings vanish. The axial squared length a² times the determinant of the normal block is one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cartesian-edge-density-klein"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.klein_jacobian_density"),
                H("The actual Klein Jacobian cancels the projective volume density"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The map divides the axial and two normal components by the time component. The actual Fréchet derivative in that ordering has signed determinant (1−|u|²)²=T⁻⁴ at the Klein image u. Multiplying by the standard Klein volume weight gives pointwise density one. The axial derivative is 1/cosh²(z), and the two normal derivatives in the axial row vanish. This multiplies the determinant of the quotient-rule normal block."))),
                DescribeRole.Theorem),
            Paragraph(Text("Direct calculation gives Lorentz pairing a sinh(z−b) with the polar normal (sinh b,cosh b,0,0). The pairing vanishes on the entire slice z=b, and its sign determines the side. Normal rotations preserve x²+y², so they fix a, time and the axial component. Integrating this local density over a glued edge star requires actual seams, measurable guarded domains and a change-of-variables argument.")))));
}
