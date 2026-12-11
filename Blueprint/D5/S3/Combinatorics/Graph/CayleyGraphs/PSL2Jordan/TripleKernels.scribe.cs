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
                Blocks(Paragraph(Text("On a finite set of size n, the equality kernel is n times the all-equal indicator minus the three pairwise equality indicators plus 2/n."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-meanzero"),
                DeclarationHandle.Create(Prefix + "MeanZero"), H("Mean-zero functions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The parameter space is the kernel of the linear map that sums all coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("psl2-jordan-finrank-meanzero"),
                DeclarationHandle.Create(Prefix + "finrank_meanZero"), H("Dimension of the parameter space"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a nonempty index type over a field, summation is onto because one can prescribe the value at a single coordinate. Its kernel has dimension one less than the number of coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-kernel-span"),
                DeclarationHandle.Create(Prefix + "kernel_span"), H("The two-kernel span"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For cyclic centered kernels constant on each signed triple class, the zero mean equations leave two parameters, the equality and signed coefficients."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-contractpair"),
                DeclarationHandle.Create(Prefix + "contractPair"), H("Third-coordinate contraction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two triple kernels send a pair of mean-zero functions to the sum of their third-coordinate contractions."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-two-copy-block-of-coefficients"),
                DeclarationHandle.Create(Prefix + "two_copy_block_of_coefficients"), H("Recovering the two-copy block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pairing the image kernels with the equality and signed kernels recovers the coefficients in their two-dimensional span. Contraction identifies the resulting block on two copies of the mean-zero space."))),
                DescribeRole.Theorem)),
        []));
}
