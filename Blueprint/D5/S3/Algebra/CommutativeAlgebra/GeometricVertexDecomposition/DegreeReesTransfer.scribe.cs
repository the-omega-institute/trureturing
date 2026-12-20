using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra.GeometricVertexDecomposition;

internal sealed class DegreeReesTransferDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/DegreeReesTransfer.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transfer of self-injectivity at minimal primes from the degree initial quotient.",
        H("Self-injectivity through the degree Rees algebra"),
        Blocks(Describe.Lean(DescribeId.Create("degree-rees-transfer-at-minimal-primes"),
            DeclarationHandle.Create(Owner + "injective_at_minimalPrime"),
            H("Transfer to an original minimal-prime localization"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text(
                    "Let S be a finite-type commutative algebra over a field k and I an ideal of S[X]. " +
                    "Suppose the minimal-prime quotients of S[X]/I all have one finite Krull dimension, " +
                    "and every minimal-prime localization of the degree initial quotient of I is " +
                    "self-injective. Then the localization of S[X]/I at any minimal prime is " +
                    "self-injective. The proof uses incidence with the special Rees fiber and " +
                    "descent through the Laurent extension."))),
            DescribeRole.Theorem))));
}
