using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PStability;

internal sealed class HalfGraphDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PStability/HalfGraph.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A unique base realization has an upward perturbation fiber with exponentially many members.",
        H("The split half-graph and its upward perturbations"),
        Blocks(
            Paragraph(Text("The left vertices are independent and the right vertices form a clique. A left label i meets a right label j when i is at most j. The construction follows the split half-graph in Erd\u0151s, Mikl\u00f3s and Soukup, Lemma 5.9 (arXiv:2405.12013v2).")),
            Describe.Lean(
                DescribeId.Create("labels"), DeclarationHandle.Create(Owner + "Labels"),
                H("Two copies of the index set"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each side has the same number of labels."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("half-graph"), DeclarationHandle.Create(Owner + "halfGraph"),
                H("The split half-graph"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cross-edge rule is the weak order between the left and right indices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("half-degree"), DeclarationHandle.Create(Owner + "halfDegree"),
                H("Degrees on the two sides"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The left degree counts cross neighbors only. The right degree also counts the other clique vertices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("half-graph-realizes"), DeclarationHandle.Create(Owner + "halfGraph_realizes"),
                H("Realization of the half-graph vector"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Count the cross neighbors on each side and the clique neighbors on the right."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("half-graph-unique"), DeclarationHandle.Create(Owner + "halfGraph_unique"),
                H("Fixed-label uniqueness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The last right label is universal. The last left label has it as its sole neighbor. Removing both labels reduces the degree vector to the smaller half-graph."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("half-graph-realization-count"), DeclarationHandle.Create(Owner + "halfGraph_realizationCount"),
                H("The base count is one"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The canonical graph gives existence and the forced edges give uniqueness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("internal-index"), DeclarationHandle.Create(Owner + "internalIndex"),
                H("Internal diagonal indices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Embed the indices strictly between the two endpoint indices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("perturbed-graph"), DeclarationHandle.Create(Owner + "perturbedGraph"),
                H("A graph for each internal subset"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the chain through both endpoints and the selected internal indices. Add the cross edge from each left chain index to its predecessor on the right. Remove each selected internal diagonal edge."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("increased-pair"), DeclarationHandle.Create(Owner + "increasedPair"),
                H("Perturbation endpoints"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The changed pair consists of the left vertex at the last index and the right vertex at the first index."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("perturbed-graph-realizes"), DeclarationHandle.Create(Owner + "perturbedGraph_realizes"),
                H("Degrees after the chain modification"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At each selected internal index one cross edge is removed and one is gained on each side. The two endpoint labels gain one each."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("perturbation-embedding"), DeclarationHandle.Create(Owner + "perturbationEmbedding"),
                H("Embedding of the internal subsets"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The missing internal diagonal edges recover the selected subset, so the construction is injective."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("perturbation-lower"), DeclarationHandle.Create(Owner + "perturbation_lower"),
                H("Exponential size of one fiber"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The subsets of k internal indices give at least two to the power k realizations in the selected fiber."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("source-ratio-lower"), DeclarationHandle.Create(Owner + "sourceRatio_lower"),
                H("Exponential lower bound on the upward ratio"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For size m at least two, the selected summand contributes at least 2^(m - 2). The denominator is one."))),
                DescribeRole.Theorem))));
}
