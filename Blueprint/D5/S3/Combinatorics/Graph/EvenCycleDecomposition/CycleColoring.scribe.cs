using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EvenCycleDecomposition;

internal sealed class CycleColoringDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/diko2026even");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic words encode simple even cycles and their exact colored edge partitions.",
        H("Colored even cycle decompositions"),
        Blocks(
            Definition("cycle-word", "CycleWord", "Cyclic words",
                "A word stores a natural number and a map from cyclic positions to vertices in Fin n. The number of positions is the stored number plus four. The edges join successive positions, including the last to the first, with endpoints in nondecreasing order."),
            Definition("even-cycle", "IsEvenCycle", "Simple even cycles",
                "A word represents a simple even cycle when its length is even and its vertex map is injective."),
            Theorem("unique-edge-position", "edgeAt_injective", "Unique position of each edge",
                "In a simple even cycle, two distinct cyclic positions cannot give the same undirected edge. Equal pairs would identify either the starting positions or both positions after swapping the endpoints. The second possibility would make two successor steps return to their start."),
            Theorem("cycle-on-one-side", "internal_filter_eq_edges_or_empty", "Cycles inside closed vertex sets",
                "If membership of a vertex set agrees at the endpoints of every edge of a cyclic word, traversal around the word propagates membership from its first vertex. The internal edge set is then the whole edge set of the word or empty."),
            Definition("colored-family", "IsDecomposition", "Exact colored partitions",
                "The family must consist of simple even cycles. Their edge sets are pairwise disjoint and their union equals the specified graph edge set. Distinct cycles of the same color have disjoint vertex sets."),
            Theorem("unique-cycle", "mem_graph_iff_existsUnique_cycle", "The cycle containing an edge",
                "An edge belongs to the graph precisely when exactly one cycle of the decomposition contains it."),
            Theorem("color-degree", "colorDegree_eq_zero_or_two", "Degree in one color",
                "A vertex belongs to at most one cycle of a given color. Its degree in that color is zero when it is absent from every such cycle and two when it lies on one."),
            Theorem("closed-color-parity", "even_internal_colorEdges", "Parity inside a set",
                "If no edge of the specified color crosses a vertex set, the internal edges of that color form a disjoint union of whole even cycles. Their number is even."),
            Definition("colored-decomposition-exists", "HasColoredEvenCycleDecomposition", "Existence with a given palette",
                "The predicate asks for a finite family satisfying the decomposition conditions with colors drawn from Fin k. A palette of size k can have unused colors."))));

    private static DocumentBlock Definition(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
