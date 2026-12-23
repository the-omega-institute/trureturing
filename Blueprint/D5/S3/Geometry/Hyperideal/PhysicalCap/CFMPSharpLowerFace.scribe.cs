using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPSharpLowerFaceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sharp lower-face cone deficit",
        H("A sharp lower-face cone deficit"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-sharp-lower-cosine"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.sharpLower"),
                H("The positive raw-length box has a sharp lower cosine envelope"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A fixed opposite cap controls the worst possible true angle even if the four adjacent raw lengths are unbounded above. The numerator factors against the product of the two adjacent side sums; each diagonal cofactor is bounded by the square of its side sum times the common target factor."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-sharp-lower-cosine-attained"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.sharpLower_attained"),
                H("The lower envelope is attained on the closed box"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Put the four adjacent coordinates at one and the opposite coordinate at the cap. The equality belongs to the closed algebraic domain and does not assert a nondegenerate tetrahedron at that corner."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-sharp-lower-cone-deficit"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace.shared_lower_face_sum_lt"),
                H("A shared explicit positive lower face is strictly below a full turn"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With opposite cap three, sine doubling converts the bound to a strict dyadic angle inequality. The sector list can reuse coordinates and can be empty. At index nine the coordinate is one plus one over 262144, and at most 1024 sectors are allowed. No statement about simultaneous gluing or fixed-carrier incidence is implicit."))),
                DescribeRole.Theorem))));
}
