using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Primes.WSS;

internal sealed class ComplementaryDeterminantDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The complementary parity rational harmonic determinant is nonsingular on every finite positive index set.",
        H("Complementary WSS harmonic determinant"),
        Blocks(
            Entry("index-set", "J", "Literal parity-indexed interval",
                "For natural u, use the integer interval from 1−u to u inclusive and filter the residue parity specified by u and an offset. The two offsets zero and one are used for the beta and alpha-prime sums respectively.", DescribeRole.Definition),
            Entry("harmonic-sum", "S", "Exact finite reciprocal-power sums",
                "The rational sum takes the reciprocal of the absolute distance from a rational center, raised to the specified power. The companion uses beta=1/3 with same parity and alpha-prime=2/5 with opposite parity.", DescribeRole.Definition),
            Entry("increment", "D_step_exact", "Exact companion first-power increment",
                "Adding two to u appends two terms of each parity-restricted sum. Their difference is the exact rational expression with numerator 2·(64/225)·(u+1) and denominator the product of (u+1)^2−4/9 and (u+1)^2−4/25.", DescribeRole.Theorem),
            Entry("odd-diagonal", "odd_diagonal", "Strictly negative odd diagonal",
                "The actual second-power difference D(u,2) is at most −9/4 for odd u, by a finite reciprocal-square bound and the zero-index term in the opposite-parity sum.", DescribeRole.Theorem),
            Entry("even-diagonal", "even_diagonal", "Strictly positive even diagonal",
                "The actual second-power difference D(u,2) is at least 4 for every positive even u, by the complementary zero-index and reciprocal-square bounds.", DescribeRole.Theorem),
            Entry("row-dominance", "actual_row_dominance", "Strict arbitrary same-parity row dominance",
                "On every finite set of positive indices distinct from a and having its parity, the sum of absolute normalized off-diagonal entries is strictly smaller than the absolute normalized diagonal. This follows from the exact increment, its telescoping bound and a finite reciprocal-square sum bound.", DescribeRole.Theorem),
            Entry("kernel", "actual_kernel_trivial", "Trivial kernel of the mixed signed matrix",
                "Partition the indices into odd and even sets. For a vector in the kernel, the two signed principal quadratic forms agree because their cross terms agree by symmetry. One is strictly negative on nonzero odd vectors and the other strictly positive on nonzero even vectors. Hence every component vanishes.", DescribeRole.Theorem),
            Entry("matrix", "companionMatrix", "The literal complementary harmonic matrix",
                "The diagonal is D(a,2); distinct indices have entry 2a(D(a,1)−D(b,1))/(b²−a²). It is the unnormalized companion determinant in the density-improvement argument.", DescribeRole.Definition),
            Entry("nonsingular", "actual_companion_nonsingular", "Complete finite nonsingularity",
                "Every actual companion matrix indexed by a finite positive natural set has nonzero rational determinant. The proof uses no generic-invertibility hypothesis. This establishes the nonsingularity component of the complementary determinant extension to Nishibuchi arXiv:2612.24870v2. The prime-distribution and modular rank estimates are separate results in the written density proof, not premises of this Lean theorem.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create("wss-complementary-determinant-" + id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
