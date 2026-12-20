using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class CoreExpansionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every original vertex is either a branch or an interior position of exactly one unoriented strand.",
        H("Recovering the simple subdivision"),
        Blocks(
            Describe.Lean(DescribeId.Create("vertex-equiv"),
                DeclarationHandle.Create(Prefix + "vertexEquiv"), H("Recover the original vertices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A core edge of length L has L−1 internal positions. The equivalence maps branch and interior coordinates to the original graph vertices."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("expanded-edge-equiv"),
                DeclarationHandle.Create(Prefix + "expandedEdgeEquiv"), H("Recover the original edges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A slot is an edge and an index from zero to L−1. Its image is the original edge between consecutive positions."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("slot-endpoints"),
                DeclarationHandle.Create(Prefix + "slot_endpoints"), H("Exact slot endpoints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The endpoints are consecutive interior positions, using branch labels at the two extremities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("core-card-balance"),
                DeclarationHandle.Create(Prefix + "core_card_balance"), H("Edge surplus preserved"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The counts of introduced interior vertices and additional edges cancel, preserving edges minus vertices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("loop-length-ge-three"),
                DeclarationHandle.Create(Prefix + "loop_length_ge_three"), H("Loop length"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Length one would be a self-edge and length two would be a reversing step."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unit-parallel-eq"),
                DeclarationHandle.Create(Prefix + "unit_parallel_eq"), H("Unit parallel edges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two unit core edges with the same unordered pair of endpoints represent the same original edge, hence the same core edge."))), DescribeRole.Theorem))));
}
