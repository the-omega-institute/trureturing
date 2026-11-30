using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Lattice.Orbifold.Paley;

internal sealed class P48pNormImageCertificateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/VertexAlgebra/Lattice/Orbifold/Paley/P48pNormImageCertificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The integral fixed rows of the order-three P48p Paley action are exactly the integral cyclic norms.",
        H("The P48p Integral Norm Image"),
        Blocks(Describe.Lean(
            DescribeId.Create("p48p-order-three-fixed-is-norm-image"),
            DeclarationHandle.Create(Prefix + "p48pOrderThree_fixed_is_norm_image"),
            H("The integral fixed rows are exactly the integral cyclic norms"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let G be the Nebe–Sloane P48p Gram matrix and let F contain the "
                    + "norm-twelve frame rows. Right multiplication by P = GFᵀ gives the frame "
                    + "pairings. If S is the signed Paley action of (tu)², the catalogue action is "
                    + "A = PSF/12. The numerator is entrywise divisible by twelve, and AP = PS. "
                    + "The matrix A has exact order three and satisfies AGAᵀ = G.")),
                Paragraph(Text("Put N = I + A + A². The minor using rows 0 through 15 and columns "
                    + "0 through 14 together with 16 has determinant −217100. Let B be its adjugate "
                    + "padded at the transposed index sets. Factoring the frame norm through the "
                    + "sixteen signed orbits reduces the check NBN = −217100 N to a 16-by-16 "
                    + "matrix identity. Since N² = 3N, the integral matrix R = B + 72367 I satisfies NRN = N.")),
                Paragraph(Text("An integral row v satisfies vA = v if and only if v = xN "
                    + "for an integral row x. If vA = v, then vN = 3v. Multiplying the splitting "
                    + "identity by v and cancelling 3 gives (vR)N = v. Conversely, A³ = I gives "
                    + "NA = A + A² + A³ = N, so every row xN is fixed by A."))),
            DescribeRole.Theorem))));
}
