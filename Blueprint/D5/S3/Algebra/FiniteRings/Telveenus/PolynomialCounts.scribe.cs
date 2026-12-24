using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings.Telveenus;

internal sealed class PolynomialCountsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact cubic permutation count is the difference of two products of prime-power counts.",
        H("Chinese remainder formula for exact cubic permutation counts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cubic-permutation-crt-card"),
                DeclarationHandle.Create("D5/S3/Algebra/FiniteRings/Telveenus/PolynomialCounts.cubic_permutation_crt_card"),
                H("Exact degree three from prime-power coefficient counts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a nonzero modulus, count the formal polynomials of degree three whose "
                    + "evaluation is bijective on the quadratic algebra. Multiply the unrestricted "
                    + "coefficient-vector counts over the prime-power factors, then subtract the "
                    + "product of the counts with zero cubic coefficient. A global cubic coefficient "
                    + "is zero exactly when it vanishes in every factor."))),
                DescribeRole.Theorem))));
}
