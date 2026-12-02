using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class PaintLowerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/PaintLower.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/sikora2026alon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/Graph/Coloring/PaintLower",
            "Lister wins on the balanced bipartite join when k + 3 is at most m.",
            "evidence-not-specified-by-formal-manifest"),
        H("Lister's strategy for small cliques"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("paint-sikora-lower-bound"),
                DeclarationHandle.Create(Prefix + "sikora_not_paintable"),
                H("Lister wins when the clique size is at least three below the side size"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For all natural m and k with k + 3 at most m, the joined graph is not paintable with k + 2 tokens per vertex.")),
                    Paragraph(Text("For the first k + 2 rounds Lister marks all remaining clique vertices and all survivors of previously chosen sides. On each untouched side Lister omits a different vertex on each round. Each untouched side has a vertex that is always marked. Before the last of these rounds is completed, touching every part would require at least k + 2 replies, so each mark is nonempty.")),
                    Paragraph(Text("To survive k + 2 rounds Painter must touch every part exactly once. The vertex omitted on a side's unique chosen round then survives with one token. The two such vertices lie on opposite sides and are adjacent, so marking them together wins even if Painter has been using partial or empty replies."))),
                DescribeRole.Theorem))));
}
