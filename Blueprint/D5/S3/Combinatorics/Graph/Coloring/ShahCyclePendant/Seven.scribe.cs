using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class SevenDocument : IScribeDocumentDefinition
{
    private const string Theorem = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven.ramsey_twenty_one";
    private static readonly LibraryNoteRef Shah = LibraryNoteRef.Create("D5/L/EdgeLabeling/shah2026hexagonpendant");
    private static readonly LibraryNoteRef LowKapbasov =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/lowkapbasov2026evencycles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary Ramsey number of an octagon with seven leaves at a single vertex is twenty-one.",
        H("Shah’s question for the octagon with seven leaves"),
        Blocks(Describe.Lean(DescribeId.Create("shah-cycle-pendant-twenty-one"), DeclarationHandle.Create(Theorem),
            H("The exact Ramsey number"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Shah, LowKapbasov),
            Blocks(
                Paragraph(Text(
                    "Every red-blue coloring of the complete graph on 21 vertices contains a monochromatic " +
                    "copy of the octagon with seven pendant edges at vertex zero. The copy preserves all " +
                    "target edges under an injective map. This resolves the pair n = 8 and k = 7 of Shah’s Question 6.1.")),
                Paragraph(Text(
                    "The lower coloring uses two red cliques of order ten with every crossing edge blue. " +
                    "Restriction to smaller orders supplies the lower bound. This is the coloring used " +
                    "in Theorem 3.6 of Low and Kapbasov.")),
                Paragraph(Text(
                    "At order 21 the proof treats degree ten in both colors and maximum degree eleven by " +
                    "neighborhood counting. Degree at least twelve in one color reduces to eight marked " +
                    "crossing cases. Their mark counts are (4, 8), (4, 9), (4, 10), (5, 8), (5, 9), (6, 8), " +
                    "(7, 7), and (8, 6). Lean checks the witness of each initial clause and checks each " +
                    "LRAT deduction against the same formula."))),
            DescribeRole.Theorem))));
}
