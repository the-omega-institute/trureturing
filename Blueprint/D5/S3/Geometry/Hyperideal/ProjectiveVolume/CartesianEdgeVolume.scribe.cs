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
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(CylindricalChart),
                Blocks(Paragraph(Text("At any point (T,S,x,y) of Lorentz norm −1 and T>0, the unique axial parameter is log((T+S)/a). Both normal coordinates are literal components, including at x=y=0."))),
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
                Blocks(Paragraph(Text("The map divides the axial and two normal components by the time component. The actual Fréchet derivative in that ordering has determinant (1−|u|²)² at the Klein image u. The axial derivative is 1/cosh²(z), and the two normal derivatives in the axial row vanish. This multiplies the determinant of the quotient-rule normal block."))),
                DescribeRole.Theorem),
            Paragraph(Text("The Lorentz pairing with a polar normal (sinh b,cosh b,0,0) is a sinh(z−b), so the sign selects a whole normal slice at the axial cut. A rotation of (x,y) fixes a and hence fixes the time and axial coordinates. The use of this local density in a glued edge star requires the actual seams, guarded domains and change of variables.")))));
}
