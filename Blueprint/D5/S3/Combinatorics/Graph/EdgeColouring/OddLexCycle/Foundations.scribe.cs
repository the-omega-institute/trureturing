using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.OddLexCycle;

internal sealed class OddLexCycleFoundationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/banerjee2026oddlex");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Native simple graph colorings express the three total-coloring conditions and supply a base edge coloring.",
        H("Total coloring and bipartite edge coloring"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("lex"),
                DeclarationHandle.Create(Owner + "lex"),
                H("Lexicographic product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The vertices are pairs. A base edge makes the two fibers completely adjacent. Within one fiber adjacency comes from the second factor. This is Definition 1.3."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("total"),
                DeclarationHandle.Create(Owner + "Total"),
                H("Proper total coloring"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The vertex and line-graph colorings separate adjacent vertices and distinct edges with a common endpoint. The incidence field separates a vertex from each incident edge."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("total-colors"),
                DeclarationHandle.Create(Owner + "colors"),
                H("The color set at a vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The range collects the vertex color and every color on an incident unordered edge."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("avdcolorable"),
                DeclarationHandle.Create(Owner + "AVDColorable"),
                H("Adjacent-vertex-distinguishing total colorability"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("For a natural palette size q, some proper total coloring with colors in Fin q must have unequal color sets at the ends of every edge."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("bipartite-linegraph-colorable"),
                DeclarationHandle.Create(Owner + "bipartite_lineGraph_colorable"),
                H("Proper edge coloring of the base"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a finite bipartite simple graph G, the line graph is colorable with Δ(G) colors, including zero when the base is edgeless. This is the upper bound in Kőnig’s line coloring theorem, cited as Lemma 2.5.")),
                    Paragraph(Text("For positive d = Δ(G), orient the edges by the bipartition and form the zero-one adjacency matrix. If the total is s, adjoin d − (s mod d) dummy edges on disjoint new rows and columns as an identity block. Each line sum stays at most d and the new total is divisible by d. The projected matchings recover multiplicity one on every original edge cell. Their indices give a proper line-graph coloring."))),
                DescribeRole.Theorem)),
        []));
}
