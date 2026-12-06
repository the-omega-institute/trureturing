using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class SignedTriangleHolonomyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordered two-reflection transport around a unit three-sphere triangle has an explicit rotor.",
        H("The signed quaternion rotor of a spherical triangle"),
        Blocks(
            Describe.Lean(DescribeId.Create("imaginary-cross"), DeclarationHandle.Create(Prefix + "imagCross"),
                H("Oriented cross product"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the cross product of the imaginary coordinates in the order i, j, k."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gram-dot"), DeclarationHandle.Create(Prefix + "gramDot"),
                H("Quaternion Gram inner product"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the four products of the corresponding real coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("edge"), DeclarationHandle.Create(Prefix + "edge"),
                H("Transport along one short edge"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For unit endpoints a and b with b different from −a, compose the point reflection "
                    + "at a with the point reflection at their geodesic midpoint. The expression acts "
                    + "on any ambient quaternion q."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("holonomy"), DeclarationHandle.Create(Prefix + "holonomy"),
                H("Ordered triangular loop"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Compose the edge transports in traversal order a to b to c to a."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("signed-transport-spec"), DeclarationHandle.Create(Prefix + "signed_transport_spec"),
                H("The full loop, its transverse rotation, and the half-angle law"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let a, b and c be unit quaternions with non-antipodal consecutive vertices. Write "
                    + "x = ⟨a,b⟩, y = ⟨b,c⟩ and z = ⟨a,c⟩, put D = 1+x+y+z, and let Δ be their Gram determinant. "
                    + "The vector v is the cross product of the imaginary parts of a⁻¹b and a⁻¹c. Its "
                    + "squared norm is Δ. The squared rotor norm N = D²+Δ = 2(1+x)(1+y)(1+z) is positive. "
                    + "In coordinates based at a, the loop acts by conjugation with (D+v)/√N. On the "
                    + "imaginary plane orthogonal to v the cosine coefficient is (D²−Δ)/N and the coefficient "
                    + "of the cross product by v is 2D/N. The reversed loop undoes the whole ambient map. "
                    + "At D = 0 the loop negates that plane, and at Δ = 0 it is the ambient identity. "
                    + "For D different from zero and any E with cosine (D²−Δ)/N, tan²(E/2) equals Δ/D²."))),
                DescribeRole.Theorem)),
        []));
}
