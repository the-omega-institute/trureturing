using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class ExactDocument : IScribeDocumentDefinition
{
    private const string Theorem = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Exact.ramsey_seventeen";
    private static readonly LibraryNoteRef Shah = LibraryNoteRef.Create("D5/L/EdgeLabeling/shah2026hexagonpendant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary Ramsey number of an octagon with five leaves at a single vertex is seventeen.",
        H("The first exact case of Shah's Question 6.1"),
        Blocks(Describe.Lean(DescribeId.Create("shah-cycle-pendant-seventeen"), DeclarationHandle.Create(Theorem),
            H("The exact Ramsey number"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Shah),
            Blocks(Paragraph(Text(
                "The balanced case and the bipartite alternative reduce the upper bound to nine marked " +
                "matrix exclusions. The kernel checks each exclusion and the graph or order interpretation " +
                "of every initial clause. The two red cliques on sixteen vertices give the lower bound. " +
                "Copies preserve the prescribed edges of the octagon and the leaves."))), DescribeRole.Theorem))));
}
