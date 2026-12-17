using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class OddMultiplicityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A parity obstruction for binary signings.",
        H("Odd point multiplicities"),
        Blocks(
            Describe.Lean(DescribeId.Create("signing-sum"),
                DeclarationHandle.Create(Prefix + "signing_sum"),
                H("Summing signed incidences"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the double sum, each pair of distinct rows contributes one modulo two. The diagonal contributes the sum of the individual row signs."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-pair-count"),
                DeclarationHandle.Create(Prefix + "odd_pair_count"),
                H("Even pair count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If each used point has odd multiplicity, each incidence sign occurs an odd number of times in the double sum. This leaves precisely the diagonal sum, so the number of unordered pairs is even."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("six-seven-obstruction"),
                DeclarationHandle.Create(Prefix + "six_seven_obstruction"),
                H("Six and seven rows"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Six rows give fifteen pairs and seven give twenty-one. Both counts are odd, ruling out any signing satisfying the pair equations when all used points have odd multiplicity."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction"))]));
}
