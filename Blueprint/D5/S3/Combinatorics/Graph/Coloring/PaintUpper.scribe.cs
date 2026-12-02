using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class PaintUpperDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/PaintUpper.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/sikora2026alon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/Graph/Coloring/PaintUpper",
            "Painter wins on the balanced bipartite join with a clique of size 42m.",
            "evidence-not-specified-by-formal-manifest"),
        H("Painter's strategy with a clique of size 42m"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("paint-sikora-upper-bound"),
                DeclarationHandle.Create(Prefix + "sikora_paintable_upper"),
                H("A clique of size 42m suffices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every positive natural m, the join with a clique of size 42m is paintable with 42m + 2 tokens per vertex.")),
                    Paragraph(Text("Write r for the remaining clique size and let the side weights be the sums of 2 to the power r divided by 2 to the power t. The clique invariant gives every remaining clique vertex at least r + s tokens, with s equal to 2, 1 or 0 in the three phases. A marked surviving side vertex doubles its weight on a side reply. On a clique reply it keeps its weight, while an unmarked side vertex halves its weight. These identities apply even when a positive token count is one.")),
                    Paragraph(Text("On rounds with no clique marks, Painter chooses the side with the greater scaled marked weight, which preserves the potential bound. On a clique-marked round, the first and second phases switch to the next phase by painting the marked vertices of side A and side B respectively when that side's unmarked weight is at most one eighth. That reply may be empty. Otherwise Painter paints one marked clique vertex, which lowers the active potential by at least one sixteenth.")),
                    Paragraph(Text("The first potential is the sum of the side weights, initially m/2. Sixteen times that potential plus 34m fits inside r. The second potential is 8m times the side A weight plus the side B weight, initially at most 2m. Sixteen times the second potential plus 2m fits inside r. The reserves keep both sides safe before the second switch. After the second switch their total weight is at most five eighths. A remaining vertex with zero tokens would have weight at least one, so Painter can finish by taking a marked clique vertex whenever possible and otherwise using the unscaled side rule."))),
                DescribeRole.Theorem))));
}
