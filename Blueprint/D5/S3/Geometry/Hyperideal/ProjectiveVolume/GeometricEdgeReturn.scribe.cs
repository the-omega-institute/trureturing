using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class GeometricEdgeReturnDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lorentz seam return and the oriented complex normal cocycle.",
        H("Lorentz seam return and the oriented complex normal cocycle"),
        Blocks(
            Describe.Lean(DescribeId.Create("geometric-return-cocycle"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn.geometric_return_cocycle"),
                H("The actual linear seams fix the axial factor and give the normal transport multiplier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the Lorentz axial-plane times complex-normal-plane chart, a specified geometric tour gives an incoming and outgoing ray in every normal plane, with the outgoing ray obtained by the oriented sector-angle phase. Each seam is real-linear, preserves the Lorentz bilinear form, fixes both specified ordered independent axial endpoint vectors, has a unit outgoing normal vector, matches it exactly as a vector to the next incoming representative, and has positive normal handedness. The real-coordinate ray-aligned map is reused from CFMPEdgeReturn. If the incoming and final rays are u and v and the angle list is θ, the composite sends (a,z) to (a,v z/(u exp(i sum θ)))."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("geometric-meridian-identity"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn.geometric_meridian_identity"),
                H("A closed ray tour of total angle 2π has identity ambient linear return"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the same geometric-tour conditions, if the last ray equals the incoming one and the sector angles sum to exactly 2π, the composite is identity on every axial and normal vector. The hypotheses must be verified for the supplied seam family, including the ray match and positive handedness. This establishes linear return and supplies one step toward a local geometric chart."))), DescribeRole.Theorem))));
}
