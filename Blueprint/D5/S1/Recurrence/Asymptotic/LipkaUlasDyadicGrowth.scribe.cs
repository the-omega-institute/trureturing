using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Asymptotic;

internal sealed class LipkaUlasDyadicGrowthDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed Fibonacci recurrence driven by the Thue-Morse word has a positive nth-root growth limit.",
        H("Lipka–Ulas dyadic growth"),
        Blocks(
            Entry("signed-sequence", "h", "The literal signed Fibonacci sequence",
                "The initial terms are zero and one. Later terms satisfy h(n+2)=t(n+2)h(n+1)+h(n), where t is the sign of the protected binary digit parity. This is the recurrence in Lipka and Ulas, arXiv:2109.15243v1, Question 5.7.",
                DescribeRole.Definition),
            Entry("pair-matrix", "V_actual", "Positive pair compression",
                "The odd-index cancellation gives H(n+2)=H(n+1)−t(n+2)t(n+1)H(n) for H(n)=−h(2n). The positive pair (H(2k),H(2k−1)) evolves by the matrix with rows (a,1),(1,1), where a=1+t(k)t(k−1) is zero or two.",
                DescribeRole.Theorem),
            Entry("aligned-block", "V_aligned_bounds", "Exact aligned dyadic block multipliers",
                "For any aligned block of length P=2^m the protected dyadic parity identity fixes all symbols except the last. The last matrix's bottom row is independent of its symbol. Writing its common block bottom row as (c,d), the positive second coordinate grows between d and 2c+d≤3d, with 0<c≤d.",
                DescribeRole.Theorem),
            Entry("log-mean", "meanLog_exists", "Cauchy logarithmic mean",
                "At fixed dyadic block size the normalized log growth is trapped near log(d)/P, with error at most log(3)/P+P log(3)/k. Choosing the block size first and then sufficiently large k proves the actual mean logarithm is Cauchy and hence convergent.",
                DescribeRole.Theorem),
            Entry("root-limit", "result", "Positive nth-root growth limit",
                "All four residue classes of original indices are exactly the positive pair coordinates, which differ by a uniformly bounded factor. Their normalized logarithms converge to one quarter of the pair exponent. Exponentiation gives a positive real g with |h(n)|^(1/n) tending to g. This settles the limit-existence clause of Question 5.7; the separate exact rational numerical enclosure is in the written proof.",
                DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create("lipka-ulas-dyadic-growth-" + id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
