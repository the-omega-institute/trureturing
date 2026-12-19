using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class CoreExpansionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Internal positions have fresh labels indexed by their core edge. Every original vertex is a branch or belongs to exactly one indexed interior.",
        H("Recovering the simple subdivision"),
        Blocks(
            Describe.Lean(DescribeId.Create("vertex-equiv"),
                DeclarationHandle.Create(Prefix + "vertexEquiv"), H("Branches and interiors recover the graph vertices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A core edge of length L has L minus one internal vertices. The vertex equivalence includes each branch and maps each interior label to the corresponding degree-two vertex."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("expanded-edge-equiv"),
                DeclarationHandle.Create(Prefix + "expandedEdgeEquiv"), H("Subdivision slots recover the graph edges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A slot consists of a core edge of length L and an index from zero through L minus one. Its two endpoints are consecutive positions, with the branch labels at the extremities."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("slot-endpoints"),
                DeclarationHandle.Create(Prefix + "slot_endpoints"), H("Exact endpoints in vertex coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first endpoint is the initial branch at slot zero and otherwise the previous interior position. The second endpoint is the terminal branch at the final slot and otherwise the next interior position."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("core-card-balance"),
                DeclarationHandle.Create(Prefix + "core_card_balance"), H("The number of edges minus vertices is preserved"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The vertex and edge counts cancel one internal vertex per extra edge introduced on each strand. Thus the original graph and the core have the same edge surplus."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("loop-length-ge-three"),
                DeclarationHandle.Create(Prefix + "loop_length_ge_three"), H("A loop has length at least three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Length one would give a self-edge and length two would give a reversing step."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unit-parallel-eq"),
                DeclarationHandle.Create(Prefix + "unit_parallel_eq"), H("A parallel class has at most one unit edge"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two length-one core edges with the same unordered pair of endpoints would give the same original edge and hence the same reversal pair."))), DescribeRole.Theorem))));
}
