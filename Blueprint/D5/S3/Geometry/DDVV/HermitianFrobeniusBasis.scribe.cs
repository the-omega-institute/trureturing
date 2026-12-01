using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.DDVV;

internal sealed class HermitianFrobeniusBasisDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/DDVV/HermitianFrobeniusBasis.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The whole Hermitian Frobenius space", H("The whole Hermitian Frobenius space"), Blocks(
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-frobenius-basis-matspace"), DeclarationHandle.Create(Owner + "MatSpace"),
                H("Entrywise real inner product"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("MatSpace A K is the twice nested L2 product over the matrix index A with entries in the scalar type K."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-frobenius-basis-pack"), DeclarationHandle.Create(Owner + "pack"),
                H("Pack an ordinary matrix"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("pack sends a square matrix to its two nested L2 products, preserving each entry."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-frobenius-basis-unpack"), DeclarationHandle.Create(Owner + "unpack"),
                H("Read an ordinary matrix"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("unpack reads the entries of a vector in MatSpace as an ordinary square matrix."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-frobenius-basis-hermitian"), DeclarationHandle.Create(Owner + "hermitian"),
                H("Hermitian subspace"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For a finite linearly ordered matrix index type and a normed real division algebra with star linear over the reals, hermitian is the real submodule of MatSpace whose unpacked matrices equal their conjugate transposes."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-frobenius-basis-basis"), DeclarationHandle.Create(Owner + "basis"),
                H("Full orthonormal basis"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Given a real orthonormal scalar basis b of a normed real division algebra with real-linear, norm-preserving star and with each star-fixed scalar a real multiple of one, basis b constructs a real orthonormal basis for the entire Hermitian subspace, indexed by UnitIndex. The scalar inner product is induced by the norm via the parallelogram law. Each distinct upper pair has disjoint support, star preserves the real inner product and the square-root factor normalizes its two entries. To span, expand each upper entry in b with coefficients multiplied by the square root of two, and each diagonal entry as a real multiple of one. Lower entries then follow by self-adjointness."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-frobenius-basis-unpack-basis"), DeclarationHandle.Create(Owner + "unpack_basis"),
                H("Explicit matrix coordinates"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For every scalar orthonormal basis b satisfying the real-diagonal hypothesis and every unit index u, unpack of basis b u is matrixUnit b u."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-frobenius-basis-commutator"), DeclarationHandle.Create(Owner + "commutator"),
                H("Real bilinear commutator"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The bilinear map on two vectors in the Hermitian subspace packs the product of their ordinary matrices minus the reverse product into MatSpace."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-frobenius-basis-commutator-norm"), DeclarationHandle.Create(Owner + "commutator_norm"),
                H("Commutator norm bridge"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For any two vectors in the Hermitian subspace, the norm of commutator equals the raw Frobenius norm of the ordinary matrix commutator."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-hermitian-frobenius-basis-unpack-norm"), DeclarationHandle.Create(Owner + "unpack_norm"),
                H("Input norm bridge"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For any vector in the Hermitian subspace, its inner product space norm equals the ordinary scoped Frobenius norm of its unpacked matrix."))),
                DescribeRole.Theorem))));
}
