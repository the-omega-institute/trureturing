using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming;

internal sealed class PairedMaskHammingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Hamming/PairedMaskHamming.";

    private static readonly LibraryNoteRef Circle =
        LibraryNoteRef.Create("D5/L/Hamming/delonrabingousseau2010circular");
    private static readonly LibraryNoteRef Square =
        LibraryNoteRef.Create("D5/L/Hamming/celiketal2020wasserstein");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum Hamming distance between finite paired-cell tables with prescribed marked masks and unmarked color totals.",
        H("Minimum Hamming Distance with Paired Mask Histograms"),
        Blocks(
            Paragraph(Text("Rows have two ordered cells. Each cell uses one of three colors. A summary records the four counts of row masks for the distinguished color and the two counts of the remaining colors across all cells.")),
            Entry("paired-mask-histogram", "histogram", "Ordered mask counts",
                "Each Boolean pair records presence of the distinguished color in the left and right positions respectively. The histogram counts rows of each type."),
            Entry("paired-mask-binary-bound", "binaryBound", "Binary distance bound",
                "Write L and R for the marked counts in the two columns, and S for the number of rows with exactly one marked cell. The bound D is the larger of the absolute split-count difference and the sum of the two absolute column-count differences."),
            Result("paired-mask-binary-minimum", "binary_minimum", "Sharp binary distance",
                "If both mask histograms sum to the size of the finite row set, every pair of realizing Boolean tables has cellwise Hamming distance at least D, and some pair attains D.",
                "Each column and the split-row indicator give lower bounds. The mask types form a square in Gray order. Cut at a median of the four cumulative differences and align the integer masses in the resulting path order. The sum of the three absolute cut imbalances is at most D, since the three ways to pair the four cumulative values give the split-count difference and the sum and difference of the column-count differences. This construction gives an actual pair of tables even when the row set is empty.",
                AssessedProvenance.FromRepo(Circle, Square)),
            Entry("paired-mask-summary", "Summary", "Three-color summary",
                "The summary contains the four marked-mask counts and the global totals K and O for the two unmarked colors."),
            Entry("paired-mask-feasible", "Feasible", "Feasible summaries",
                "The four histogram counts sum to the number of rows and K plus O equals the number of unmarked cells."),
            Entry("paired-mask-realizes", "Realizes", "Realizing a summary",
                "The actual distinguished-color mask has the given histogram and the actual unmarked colors have the given totals."),
            Entry("paired-mask-completion-bound", "completionBound", "Completion of fixed masks",
                "Let d be the distance between the fixed masks and let B be the absolute difference between their signed K minus O color imbalances. The completion bound is the larger of d and the natural quotient of d+B by two. On feasible masks the numerator is even, since both d and B have the parity of the difference of the numbers of unmarked cells."),
            Result("paired-mask-fixed-minimum", "fixed_mask_minimum", "Sharp completion for fixed masks",
                "On any finite cell set, for any two fixed masks and unmarked color totals that sum to the corresponding unmarked counts, every completion has distance at least the completion bound and some completion attains it. The numerator of the half-sum is even.",
                "A mask mismatch contributes one forced error and can change the signed imbalance by one. A mismatch between the two unmarked colors can change the signed imbalance by two. For attainment, reserve as many common unmarked cells as possible for matching colors, up to the minimum total of that color across the two tables. Fill the remaining unmarked cells on each side separately. These choices attain the lower bound including when one color is absent."),
            Entry("paired-mask-bound", "bound", "Minimum from summaries",
                "Use binary distance D in the fixed-mask completion bound. The completion bound is nondecreasing in the mask distance."),
            Result("paired-mask-minimum-distance", "minimum_distance", "Attained minimum over realizing tables",
                "For two feasible summaries on any finite row set, every pair of realizing three-color tables has cellwise Hamming distance at least the bound and some pair attains it. The numerator of the half-sum is even.",
                "Take the optimal binary alignment and complete it optimally. Conversely any pair of tables has mask distance at least D. For parity, each term in the binary maximum has the parity of the difference of the two unmarked totals, which is also the parity of the absolute difference of K minus O."),
            Result("paired-mask-feasible-iff", "feasible_iff", "Feasibility is exact",
                "A summary is feasible if and only if some table on the specified finite row set realizes it.",
                "A realizing table partitions its rows by mask and its unmarked cells by color. Conversely, apply the attained minimum to two copies of the same feasible summary."),
            Paragraph(Text("The cyclic median construction is the discrete circular transport formula of Delon, Rabin and Gousseau, Section 2.2.3. The normalized binary distance is also given by the two-bit Hamming Wasserstein unit ball in Example 3 of Celik, Jamneshan, Montufar, Sturmfels and Venturello. The integer alignment and common-cell completion above describe the exact finite-table problem.")))));

    private static DocumentBlock Entry(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Result(string id, string name, string title, string statement, string proof, AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
