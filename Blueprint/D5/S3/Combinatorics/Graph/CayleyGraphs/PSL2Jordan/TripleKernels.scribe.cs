using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class TripleKernelsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/TripleKernels.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Centered triple kernels", H("Centered triple kernels"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-equalitykernel"),
                DeclarationHandle.Create(Prefix + "equalityKernel"), H("The equality kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a finite set of size n, over a coefficient field K, take n times the all-equal indicator minus the three pairwise equality indicators plus 2/n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("psl2-jordan-meanzero"),
                DeclarationHandle.Create(Prefix + "MeanZero"), H("Mean-zero functions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite index type and a coefficient field K, the mean-zero space is the kernel of the linear map summing all coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("psl2-jordan-finrank-meanzero"),
                DeclarationHandle.Create(Prefix + "finrank_meanZero"), H("Dimension of the parameter space"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a nonempty finite index type over a coefficient field, summation is onto because one can prescribe the value at a single coordinate. Its kernel has dimension one less than the number of coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-kernel-span"),
                DeclarationHandle.Create(Prefix + "kernel_span"), H("The two-kernel span"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let X be a finite index type and K a field in which |X| and 2 are nonzero. Suppose T is zero on repetitions and takes values ±1 on distinct triples. Both T and f are cyclic and have zero third-coordinate sums. Suppose f is constant on the diagonal, on the pattern a = b ≠ c, and on each sign class of distinct triples. Then f is a linear combination of the equality kernel and T. The conclusion gives existence of coefficients and allows degenerate spans."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-contractpair"),
                DeclarationHandle.Create(Prefix + "contractPair"), H("Third-coordinate contraction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite index type X and a coefficient field K, two triple kernels send a pair of mean-zero functions on X to the sum of their third-coordinate contractions, a function on X × X."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("psl2-jordan-two-copy-block-of-coefficients"),
                DeclarationHandle.Create(Prefix + "two_copy_block_of_coefficients"), H("Recovering the two-copy block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a coefficient field K, suppose |X|, 2 and N = |X|(|X|−1)(|X|−2) are nonzero in K. The signing kernel T is cyclic, centered in its third coordinate, zero on repeats, valued in ±1 on distinct triples, and changes sign under the first-coordinate swap. If the images of the equality and signing kernels under the pair operator are cyclic, centered and constant on the required equality and sign classes, their four pairings give the block on the contracted copies when they are N times the entries (d,dε,−dε,−d)."))),
                DescribeRole.Theorem)),
        []));
}
