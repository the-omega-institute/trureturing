using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class BipartiteDocument : IScribeDocumentDefinition
{
    private const string Theorem = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Bipartite.bipartiteAlternative";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A red path or blue octagon occurs in every two-coloring of the eight-by-six crossing.",
        H("The bipartite alternative"),
        Blocks(Describe.Lean(DescribeId.Create("shah-bipartite-alternative"), DeclarationHandle.Create(Theorem),
            H("Forcing in the bipartite crossing"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The red path has four distinct vertices on the eight-vertex side and three distinct " +
                "vertices on the six-vertex side, with both endpoints on the eight-vertex side. The blue " +
                "witness is an alternating cycle with four distinct vertices on each side. The kernel checks " +
                "a refutation with 323 path clauses, 515 cycle clauses, 139 row-order clauses, and 110 " +
                "column-order clauses, together with the witness for each initial clause. Simultaneous " +
                "lexicographic relabeling transfers the disjunction back to every crossing."))),
            DescribeRole.Theorem))));
}
