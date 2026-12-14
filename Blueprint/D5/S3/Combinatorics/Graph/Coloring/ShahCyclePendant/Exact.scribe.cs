using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class ExactDocument : IScribeDocumentDefinition
{
    private const string Theorem = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Exact.ramsey_seventeen";
    private static readonly LibraryNoteRef Shah = LibraryNoteRef.Create("D5/L/EdgeLabeling/shah2026hexagonpendant");
    private static readonly LibraryNoteRef LowKapbasov =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/lowkapbasov2026evencycles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary Ramsey number of an octagon with five leaves at a single vertex is seventeen.",
        H("The first exact case of Shah's Question 6.1"),
        Blocks(Describe.Lean(DescribeId.Create("shah-cycle-pendant-seventeen"), DeclarationHandle.Create(Theorem),
            H("The exact Ramsey number"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Shah, LowKapbasov),
            Blocks(
                Paragraph(Text(
                    "The least positive order at which every red-blue coloring of the complete graph contains " +
                    "an ordinary monochromatic copy of C₈⁵ is 17. An ordinary copy is an injective map " +
                    "preserving the eight cycle edges and the five edges from the root to the leaves. " +
                    "This is the pair n = 8 and k = 5 in Shah's Question 6.1.")),
                Paragraph(Text(
                    "The balanced argument handles red degree eight at every vertex. Otherwise, some vertex " +
                    "has degree at least nine in one color. The eight-by-six crossing yields a red path or blue " +
                    "octagon, reducing the unresolved configurations to eight-by-eight matrices. The admissible " +
                    "pairs of mark counts on and off the cycle are (4, 5), (4, 6), (4, 7), (5, 6), (4, 8), " +
                    "(5, 7), (6, 6), (7, 5), and (8, 4). The kernel checks the LRAT trace for the bipartite " +
                    "alternative and for each marked pair, together with the graph or order interpretation " +
                    "of every initial clause.")),
                Paragraph(Text(
                    "The two red eight-cliques with blue cross edges avoid the target on sixteen vertices. " +
                    "This is the lower coloring from Theorem 3.6 of Low and Kapbasov."))),
            DescribeRole.Theorem))));
}
