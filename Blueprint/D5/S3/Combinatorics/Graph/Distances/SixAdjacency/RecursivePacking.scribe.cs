using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.SixAdjacency;

internal sealed class RecursivePackingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/SixAdjacency/RecursivePacking.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed-depth four-point packings.",
        H("Fixed-depth four-point packings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-adjacency-recursive-pair-deficit"),
                DeclarationHandle.Create(Owner + "depthPacking_uncovered"),
                H("Uncovered pairs at depth d"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At depth d on n points, the number of uncovered pairs is at most 7dn + n²/(2·4ᵈ). At each "
                    + "nontrivial node, take four equal groups of the largest odd size at most n/4. At most seven "
                    + "points remain outside the groups. The transversal layer covers every pair between groups."))),
                DescribeRole.Theorem)),
        []));
}
