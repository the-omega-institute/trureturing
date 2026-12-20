using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hypergraphs;

internal sealed class GenkinWidthThirtyEightDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyEight.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/genkin2026boxfree");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every binary coloring of the 3 × 38 × 41 grid contains a monochromatic box.",
        H("Genkin’s layer bound at width 38"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("width-thirty-eight-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("Box-free coloring at the layer bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The claim asserts the existence of a binary coloring of the 3 × 38 × 41 grid "
                    + "with no monochromatic box. A box consists of two distinct rows, two distinct "
                    + "columns and two distinct layers. It is monochromatic when all eight "
                    + "combinations of those coordinates have a common color."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("width-thirty-eight-refuted"),
                DeclarationHandle.Create(Owner + "result"),
                H("Height 41 is impossible"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "At width 38, the six balanced label sizes are four sixes and two sevens. "
                        + "They give 102 monochromatic rectangles per layer in Genkin’s formula. "
                        + "Dividing the 4218 available rectangle slots by 102 and rounding "
                        + "down gives the layer bound of 41.")),
                    Paragraph(Text(
                        "In each column of each layer, choose two rows of the same color. "
                        + "The unordered row pair and its common color give six possible labels. "
                        + "One label occurs at least 260 times. Its columns in each layer form a block, "
                        + "and a repeated column pair across blocks would give a monochromatic box.")),
                    Paragraph(Text(
                        "For a block of size d, six times d is at most the number of its pairs plus 21. "
                        + "The budget of 703 column pairs forces exactly 260 incidences and at most "
                        + "four units of total excess in these inequalities. The blocks through any "
                        + "column cover disjoint sets of other columns. Each block also meets each "
                        + "other block in at most one column. Together these counts bound the block "
                        + "sizes by seven and force exactly six columns of replication six.")),
                    Paragraph(Text(
                        "Each size-seven block contains at least two replication-six columns. "
                        + "The fifteen pairs among the six columns give at most thirty incidences "
                        + "with size-seven blocks. At each of these columns, six blocks must cover "
                        + "all but its uncovered neighbors. At most eight neighbors are uncovered in "
                        + "total across all columns, so the six columns require at least thirty-four "
                        + "size-seven incidences. This contradiction gives a monochromatic box and "
                        + "implies N(3,38) is at most 40."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("genkin-2026-layer-bound-width-38"),
                    ResolutionKind.Refuted, [])))));
}
