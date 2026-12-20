using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class ChenFangKitaevZhangPlateauxDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/ChenFangKitaevZhangPlateaux";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/chenfangkitaevzhang2025multidimensional");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Whole-row value transpositions pair marked maximal and additive plateau occurrences.",
        H("A bijection between marked plateaux"),
        Blocks(
            Paragraph(Text(
                "In Problem 5.3, a (3, n)-permutation has two ordered permutation rows on "
                + "the values 0 through n−1. Its fixed index row is implicit. At a column, "
                + "levMax takes the maximum of the two row entries and levSum takes their sum. "
                + "An occurrence of the consecutive pattern 11 specifies a left column i "
                + "with i+1 < n and requires equality of the levels at i and i+1.")),
            Node("row-reflection", "swapRow", "Value transposition in a row",
                "Take any two distinct columns of a permutation row and put their entries "
                + "in increasing order x < y. Postcompose the row with the transposition of "
                + "the values y and x+n−y throughout the entire row.",
                DescribeRole.Definition),
            Node("row-reflection-properties", "swapRow_spec", "Effect at the two columns",
                "The smaller value stays x and the larger value becomes x+n−y. Each strict "
                + "orientation holds after reflection if and only if it held before. The "
                + "new gap is n−y. The whole row is fixed exactly when 2y = x+n.",
                DescribeRole.Lemma),
            Node("row-reflection-involution", "swapRow_involution", "The row map is an involution",
                "Reflect the row twice at the same distinct columns. The smaller entry stays "
                + "fixed and the second reflection takes x+n−y back to y. The second "
                + "transposition undoes the first throughout the whole row.",
                DescribeRole.Lemma),
            Node("plateau-transport", "result", "The marked map transports the plateau condition",
                "For every n and every marked pair of permutation rows, the original columns "
                + "have equal maxima exactly when their reflected columns have equal sums. "
                + "Equal column maxima require opposite row orientations and equal row maxima. "
                + "Equal column sums require opposite row orientations and equal row gaps. "
                + "Reflection preserves both orientations and makes each gap n minus the original "
                + "row maximum, so the two tests agree.",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chen-fang-kitaev-zhang-2025-marked-plateaux"), ResolutionKind.Proved)),
            Node("marked-plateau-equivalence", "markedPlateauEquiv", "Equivalence of actual occurrences",
                "For each n, restrict the marked map to maximal-level plateaux in the forward "
                + "direction and to additive-level plateaux in the inverse direction. Both "
                + "directions transform the ordered rows and keep the marked column. Applying "
                + "the map twice restores both rows. The occurrence types are empty for n below 2. "
                + "At n = 2 both rows are fixed because the selected values are 0 and 1.",
                DescribeRole.Definition))));

    private static DocumentBlock.Describe Node(
        string id, string name, string heading, string prose, DescribeRole role,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, openProblemResolutionClaim: resolution);
}
