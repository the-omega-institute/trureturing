using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.DDVV;

internal sealed class GaussianDDVVComplexRepresentationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/LinearAlgebra/gelitangzhou2024ddvv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GSE in ordinary complex Frobenius norm", H("GSE in ordinary complex Frobenius norm"), Blocks(
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-scalarblock"), DeclarationHandle.Create(Owner + "scalarBlock"),
                H("Scalar quaternion representation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("For a quaternion q=a+bi+cj+dk, scalarBlock q is the two by two complex matrix with entries a+bi, c+di in the first row and −c+di, a−bi in the second. This is the paper’s representation of z+w j."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-complexrepresentation"), DeclarationHandle.Create(Owner + "complexRepresentation"),
                H("Matrix complex representation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("For any finite index type A and a quaternionic matrix X on A, complexRepresentation X on Fin 2 × A assigns at ((a,i),(b,j)) the entry (a,b) of scalarBlock(X i j)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-representation-mul"), DeclarationHandle.Create(Owner + "representation_mul"),
                H("Preserved multiplication"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For all square quaternionic matrices X and Y on the finite index, complexRepresentation (XY) equals complexRepresentation X multiplied by complexRepresentation Y."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-representation-norm"), DeclarationHandle.Create(Owner + "representation_norm"),
                H("Doubled norm square"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("For every square quaternionic matrix X, the squared ordinary complex Frobenius norm of complexRepresentation X is twice the raw quaternionic squared Frobenius norm of X. This is obtained by summing the scalar block norm identity over all matrix entries."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-quotient-half"), DeclarationHandle.Create(Owner + "quotient_half"),
                H("Pointwise half factor"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For every finite family B of square quaternionic matrices, the DDVV quotient of the standard complex representations is half the raw quaternionic quotient, including the all-zero family. The numerator doubles and the denominator quadruples."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-gse-complex-expectation"), DeclarationHandle.Create(Owner + "gse_complex_expectation"),
                H("Complex representation GSE expectation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For positive n and m and sigma > 0, with d=n+4 choose(n,2), the expected DDVV quotient of the standard complex representations of sample quaternionBasis (sigma times z) under gaussianCoordinates is 2n(m−1)(d−1)/[d(md+2)]. The complex matrices have order 2n."))),
                DescribeRole.Theorem))));
}
