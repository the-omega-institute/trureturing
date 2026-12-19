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
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.klein_preimage_unique"),
                H("The Cartesian chart has one inverse at each open-ball point"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(CylindricalChart),
                Blocks(Paragraph(Text("For a Klein point (s,u,v) with s²+u²+v²<1, lift it to (T,Ts,Tu,Tv) with T=1/√(1−s²−u²−v²). Use x=Tu, y=Tv and z=arsinh(Ts/a). The signed axial coordinate is chosen by S=a sinh z. The future unit condition fixes T, giving uniqueness across both axial signs and at the axis. The cited boost and rotation supply the underlying cylindrical chart."))),
                DescribeRole.Theorem),
            Paragraph(Text("For the Lorentz tangent Gram matrix, differentiating the chart gives zero axial-normal pairings. The axial squared length is a² and the normal block has determinant 1/a². Their product is one.")),
            Describe.Lean(DescribeId.Create("cfmp-cartesian-edge-density-klein"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeVolume.klein_jacobian_density"),
                H("The actual Klein Jacobian cancels the projective volume density"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The map divides the axial and two normal components by the time component. The actual Fréchet derivative in that ordering has signed determinant T⁻⁴. The future unit equation gives 1−|u|²=T⁻² at the Klein image u, so multiplication by the standard Klein volume weight gives pointwise density one. The axial derivative is 1/cosh²(z), and the two normal derivatives in the axial row vanish. This multiplies the determinant of the quotient-rule normal block."))),
                DescribeRole.Theorem),
            Paragraph(Text("Direct calculation gives Lorentz pairing a sinh(z−b) with the polar normal (sinh b,cosh b,0,0). The pairing vanishes on the entire slice z=b, and its sign determines the side. Normal rotations preserve x²+y², so they fix a, time and the axial component. Integrating this local density over a glued edge star requires actual seams, measurable guarded domains and a change-of-variables argument.")))));
}
