using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenNormChainDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GoldenNormChain", H("Finite golden norm coefficient chains"), Blocks(
            Describe.Lean(DescribeId.Create("logarithmic-coeff-mul-prime"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNormChain.logarithmicCoeff_mul_prime"),
                H("Prime-field logarithmic coefficient Frobenius"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite multiset of inverse root values in the prime field, multiplication of the power index by p leaves its signed power sum unchanged."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("logarithmic-coeff-prime-chain"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNormChain.logarithmicCoeff_prime_chain"),
                H("Iterated prime-power chain"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same signed power sum is constant along every finite iterated prime-power chain."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("chain-pairing"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNormChain.chainPairing"),
                H("Exact chain sum pairing"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an arbitrary finite rectangular arrangement of coefficients, pairing with a coordinate that is constant within each chain is exactly pairing with the chain sums."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prime-chain-pairing"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNormChain.primeChainPairing"),
                H("Prime-power logarithmic pairing"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For prime-field inverse root values, the prime-power chain reduction of the logarithmic coefficient pairing is exact."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("chain-pairing-zero-iff"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNormChain.chainPairing_zero_iff"),
                H("Complete independent-coordinate obstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite chain pairing vanishes for every independent formal test coordinate if and only if each chain sum vanishes. No polynomial realization of all coordinates is claimed here."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-chain-refinement"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNormChain.signedChainRefinement"),
                H("Actual golden signed refinement in the prime field"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected conductor-five integer weight refinement identity descends to the prime field."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-chain-refinement-pairing"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenNormChain.signedChainRefinementPairing"),
                H("Weighted golden signed refinement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual signed refinement preserves an arbitrary finite linear pairing with a common weight for each coarse block."))), DescribeRole.Theorem))));
}
