using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class ZeroAngleCuspAnnulusDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact cusp annulus geometry at the zero-angle octahedron",
        H("Exact cusp annulus geometry at the zero-angle octahedron"), Blocks(
            Describe.Lean(DescribeId.Create("zero-octahedron-cusp-return"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.exact_return"),
                H("The alternating actual side reflections fix the null vector while translating its horospheres"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two opposite side mirrors translate the horospherical screen by four times the height, preserving the other screen coordinate and the actual ray, not merely its projective class. A cycle of twice as many rectangles as mirror pairs has its degree as its circumference-to-width ratio."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-octahedron-adjacent-packing"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.adjacent_disjoint"),
                H("Adjacent ideal vertices have an exact horoball product cutoff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The scaled product minus one is a sum of squares on the actual future unit sheet. Below the equality level the two cusp neighborhoods cannot overlap."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-octahedron-contact-witness"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.contact_witness"),
                H("Every positive tangency level pair is attained on the common octahedral edge"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Lorentz vector is the positive linear combination of the literal adjacent ideal vertex rays with the two prescribed coefficients."))), DescribeRole.Theorem))));
}
