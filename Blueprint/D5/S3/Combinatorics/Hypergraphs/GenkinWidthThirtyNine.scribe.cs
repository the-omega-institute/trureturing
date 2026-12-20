using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hypergraphs;

internal sealed class GenkinWidthThirtyNineDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Hypergraphs/GenkinWidthThirtyNine.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/genkin2026boxfree");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every binary coloring of the 3 × 39 × 41 grid contains a monochromatic box.",
        H("Genkin’s layer bound at width 39"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("width-thirty-nine-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("Box-free coloring at the layer bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The claim asserts the existence of a binary coloring of the 3 × 39 × 41 grid "
                    + "with no monochromatic box. A box consists of two distinct rows, two distinct "
                    + "columns and two distinct layers. It is monochromatic when all eight "
                    + "combinations of those coordinates have a common color."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("width-thirty-nine-refuted"),
                DeclarationHandle.Create(Owner + "result"),
                H("Height 41 is impossible"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "In each column of each layer, choose two rows of the same color. "
                        + "The unordered row pair and its common color give six possible labels. "
                        + "One label occurs at least 267 times. Its columns in each layer form a block, "
                        + "and a repeated column pair across blocks would give a monochromatic box.")),
                    Paragraph(Text(
                        "For a block of size d, six times d is at most the number of its pairs plus 21, "
                        + "with equality exactly at sizes six and seven. The sum of these inequalities "
                        + "and the bound of 741 available pairs force equality in every block. "
                        + "There are twenty size-six blocks and twenty-one size-seven blocks, "
                        + "and every pair of columns lies in exactly one block.")),
                    Paragraph(Text(
                        "At each column the size-six and size-seven blocks through it partition the "
                        + "other 38 columns into sets of five and six, respectively. "
                        + "The only nonnegative counts are four sets of five and three sets of six. "
                        + "Counting incidences with the size-seven blocks by columns gives 117. "
                        + "Counting by layers gives 147. Thus every coloring has a monochromatic box, "
                        + "so N(3,39) is at most 40."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("genkin-2026-layer-bound-width-39"),
                    ResolutionKind.Refuted, [])))));
}
