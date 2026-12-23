using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class OrthogonalityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Orthogonality.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Distinct unit complex frequencies have diagonal finite-packet square energy.",
        H("Cesaro orthogonality of finite exponential packets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("characteraverage"),
                DeclarationHandle.Create(Prefix + "characterAverage"),
                H("CharacterAverage"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a complex number z and natural N, the character average is (sum_(n<N) z to the nth power)/N. Its value at N=0 is zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("characteraverage-tendsto"),
                DeclarationHandle.Create(Prefix + "characterAverage_tendsto"),
                H("CharacterAverage tendsto"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every unit complex z, the character average tends to one when z=1, and to zero when z differs from one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-packet-energy-tendsto"),
                DeclarationHandle.Create(Prefix + "finite_packet_energy_tendsto"),
                H("Finite packet energy tendsto"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let s be a finite set in any index type, and let r and c be complex functions on that type. Assume that r has unit norm at each point of s and is injective on s. Then the average of the squared norm of sum_(j in s)c(j) times r(j)^n, over n<N, tends to the sum over s of the squared norms of c(j). Empty s is included."))),
                DescribeRole.Theorem))));
}
