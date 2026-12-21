using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.SixAdjacency;

internal sealed class GraphPackingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/SixAdjacency/GraphPacking.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Packing the old points of the graph.",
        H("Packing the old points of the graph"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-adjacency-retained-block-count"),
                DeclarationHandle.Create(Owner + "keptOldPacking_finite_bound"),
                H("Number of surviving blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With c copies, put n = 9c and let B count the blocks retained at depth d. Then binom(n,2) ≤ "
                    + "6B + 216c + 7dn + n²/(2·4ᵈ). Discarding each block that repeats a copy costs six pairs, and "
                    + "at most 36c blocks are discarded."))),
                DescribeRole.Theorem)),
        []));
}
