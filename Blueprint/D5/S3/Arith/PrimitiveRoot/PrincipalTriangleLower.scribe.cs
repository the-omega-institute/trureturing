using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PrimitiveRoot;

internal sealed class PrincipalTriangleLowerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An unconditional principal triangular sum",
        H("An unconditional principal triangular sum"), Blocks(
            Describe.Lean(DescribeId.Create("triangle-mangoldt-sum"),
                DeclarationHandle.Create(Prefix + "smoothedMangoldt"),
                H("The strict triangular Mangoldt sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The natural range ends at ceil(x)-1, exactly the natural numbers n<x. " +
                    "Lambda is the actual von Mangoldt function and Lambda(0)=Lambda(1)=0. " +
                    "At integer endpoints the entering term has weight zero. " +
                    "For x<=0 the range is empty."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("triangle-principal-equality"),
                DeclarationHandle.Create(Prefix + "principal_smoothedCharacterSum_eq"),
                H("The full principal Mangoldt sum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For a prime modulus p, the real principal character sum equals " +
                    "smoothedMangoldt(p). Every nonzero n<p is a unit modulo p and " +
                    "the principal character is one there; Lambda(0)=0 removes the " +
                    "zero term. This identity needs no zero hypothesis and retains " +
                    "prime powers. PrincipalTriangleLower uses it for its unconditional " +
                    "Chebyshev lower bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("principal-triangle-large"),
                DeclarationHandle.Create(
                    "D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower." +
                    "principal_smoothedCharacterSum_large"),
                H("A linear principal term without RH"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For every prime p≥5000000, the real part of the triangular sum " +
                    "for the principal character is at least (23/50)p. The sum retains " +
                    "all von Mangoldt prime powers. A prime power that is a primitive " +
                    "root supplies its prime base as a primitive root in the sieve.")),
                Paragraph(Text(
                    "ChebyshevThirty.psi_nat_lower supplies ψ(n)≥cn−5(1+log n), " +
                    "where c=log(2)/2+log(3)/3+log(5)/5−log(30)/30 and c≥921/1000. " +
                    "Exact discrete summation gives S(p)=p⁻¹Σ(k<p)ψ(k), hence " +
                    "S(p)≥c(p−1)/2−5(1+log p). The tangent bound for log at five " +
                    "million implies log p≤p/50000 throughout this range, yielding " +
                    "the stated bound. The prime-modulus principal sum is identified " +
                    "with S(p) using Triangular.Principal.principal_smoothedCharacterSum_eq. " +
                    "No zeta zero hypothesis is used in this proof. The explicit loss " +
                    "relative to p/2 is epsilon=1/25; the smaller primes are handled " +
                    "by separate kernel certificates."))), DescribeRole.Theorem))));
}
