using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CycleSystems;

internal sealed class CorryCycleSystemsBookDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CycleSystems/Book.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/corry2025cycle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The common spine edge and the two-edge paths through the page vertices partition the edges.",
        H("Circuits of a book graph"),
        Blocks(
            Describe.Lean(DescribeId.Create("corry-book"), DeclarationHandle.Create(Prefix + "bookOn"),
                H("The book of order n"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For n at least three, bookOn n has a common spine edge and n − 2 triangular pages. The page tips are distinct and have degree two. The spine edge itself is one path between the two spine vertices."))), DescribeRole.Definition),
            Paragraph(Text("A circuit contains exactly two distinct spine-to-spine paths. A circuit that reaches a tip must use both of its incident edges, and degree two at a spine vertex then forces exactly two paths. Conversely two distinct paths give a triangle or a quadrilateral. This partitions every cycle-system member into whole path blocks."))),
        []));
}
