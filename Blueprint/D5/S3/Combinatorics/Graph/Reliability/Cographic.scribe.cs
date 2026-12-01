using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Reliability;

internal sealed class CographicDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Reliability/Cographic.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/wuliluolai2026reliability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting edge labels retains the vertex set. A simple cycle uses distinct cyclic vertices and distinct labels, admitting a loop and a cycle consisting of two parallel edges.",
        H("Cographic algebra of a labelled multigraph"),
        Blocks(
            Node("sum_edgeVariable_eq_zero", "Cycle relations",
                "The sum of the quotient variables of the edges of each simple cycle vanishes."),
            Node("prod_edgeVariable_mem_degreePiece", "Products in the quotient grading",
                "The product of the variables of an edge set belongs to the homogeneous piece of degree equal to the size of that set."),
            Node("deletable_size_bound", "Size of a spanning deletion",
                "A deletable set has at most the number of edges minus the number of vertices plus one elements."),
            Node("exists_deletable_of_rank_size", "A deletion retaining a spanning tree",
                "For a connected finite multigraph, lift each edge of a spanning tree of the underlying simple graph to an edge label. Deleting the other labels attains the size bound."),
            Node("cycleColumns_independent_iff", "Independent columns and connectivity",
                "Suppose the original multigraph is connected, its edge-label set is finite, and the row indicators span its binary cycle space. The columns indexed by a set of deleted edges are independent over the field with two elements exactly when deletion preserves connectivity. A cut gives a dependence and a surviving path isolates a deleted edge in a simple cycle."),
            Node("matching", "Distinct supporting cycles",
                "The linear representative selection theorem supplies an injection from a deletable edge set into basis cycles containing those labels."),
            Node("reliabilityR_factorization", "Normalized reliability polynomial",
                "For a nonempty finite vertex set and deletable sets satisfying the size bound, the ordinary all-terminal polynomial is the product of the normalized polynomial and the survival factor with exponent one less than the vertex count."),
            Node("degreePiece_eq_deletableSquarefreePiece", "Squarefree spanning",
                "Suppose the graph has finitely many edge labels and the rows come from a finite family of simple cycles in the graph, with independent columns for every deletable edge set. The degree-n quotient piece equals the span of squarefree monomials of deletable n-element sets. A cut monomial vanishes, and the cycle equations replace repeated variables with variables outside the support."),
            Node("independentDeletableColumns", "Independent cographic columns",
                "A binary basis of simple cycles in a connected multigraph supplies the independent-column condition for all deletable sets.")),
        []));

    private static DocumentBlock Node(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
