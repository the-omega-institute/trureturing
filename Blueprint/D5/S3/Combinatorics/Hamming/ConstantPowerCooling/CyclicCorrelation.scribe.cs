using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CyclicCorrelationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCorrelation.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Testing seven cyclic intersections.",
        H("Cyclic differences"),
        Blocks(
            Describe.Lean(DescribeId.Create("cyclic-correlation"),
                DeclarationHandle.Create(Prefix + "correlation_test"),
                H("A modular dot product"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Encode each offset by a power of sixteen and negate the exponent on the second side modulo seven. Multiplication modulo 268435455 wraps exponents at seven. Summing the products over columns therefore records all seven difference multiplicities. When each count is at most fourteen the resulting integer is below the modulus and has no carries. Its digits are all two exactly when the residue is 35791394."))),
                DescribeRole.Theorem)),
        []));
}
