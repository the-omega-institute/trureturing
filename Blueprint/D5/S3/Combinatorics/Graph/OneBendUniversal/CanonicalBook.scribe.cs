using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal;

internal sealed class CanonicalBookDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/everett2010smalluniversal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A marked layout of a spanning supergraph restricts to each subgraph on the same labels. The ranks remain injective and every requirement about existing edges is inherited.",
        H("Restriction to subgraphs"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "marked_of_schedule"),
                H("Marked layout from a spine insertion schedule"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A schedule has positive order n, starts with the singleton contour containing label zero, and for each k with k+1 less than n decomposes the old contour into (L ++ [a]) ++ (D ++ R). The new contour is (L ++ [a]) ++ (new :: R). Every earlier neighbor of the new label is a, belongs to D, or belongs to the first position of R. Inductively shifting old ranks and placing the new incident marks maintains a marked layout and the visibility invariant of the contour. The final marked layout is on all vertices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-2"),
                DeclarationHandle.Create(Prefix + "marked_canonical"),
                H("Canonical orderings give marked layouts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any canonical ordering of a graph, the sequence of contour insertions gives a spine schedule. The initial triangle, contiguous earlier neighbors, and replacement of the absorbed contour interval establish the schedule, which produces a marked layout on the original labels."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-3"),
                DeclarationHandle.Create(Prefix + "marked_subgraph"),
                H("Restriction to subgraphs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A marked layout of a spanning supergraph restricts to each subgraph on the same labels. The ranks remain injective and every requirement about existing edges is inherited."))), DescribeRole.Theorem))));
}
