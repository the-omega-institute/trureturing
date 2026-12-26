using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class TwoRowWidthOnsetDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "TwoRowWidthOnset";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two incomparable covering rows determine the first width for every positive even shift.",
        H("Exact Width Onset for Two-Row Covers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-cover-even-shift-iff"),
                DeclarationHandle.Create(Module + ".two_cover_even_shift_iff"),
                H("Width-by-width criterion for an even shift"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a wall-free whole-block rectangle, with k bilateral axes and nearest coarse Manhattan "
                        + "distance D. At each width, minimize the full tick over admissible source families. On "
                        + "each bilateral axis assign the positive sign to the larger margin, choosing the right "
                        + "margin at a tie. Weight each sign by the absolute difference between its margins. A "
                        + "direction is feasible when the weighted signed sum is at least 2D-B, where B sums "
                        + "both margins on each bilateral axis and twice the available margin on each other "
                        + "axis. Its positive set consists of the axes with positive signs.")),
                    Paragraph(Text(
                        "Suppose every feasible positive set contains one of two incomparable feasible sets "
                        + "S and T. Write a and b for their exclusive sizes, "
                        + "with a at most b, and write c for the size of their intersection. At width r+1, "
                        + "put e equal to r modulo two. Under a positive even shift q the eventual tick gain is "
                        + "(q/2)(2D-k+c). At that width the shift gives this gain exactly when "
                        + "b e - a r is at most e times (a+b) modulo two.")),
                    Paragraph(Text(
                        "The frozen odd-grid theorem gives the odd score and forces a=1. At even radii, "
                        + "averaging the two row scores cancels the exclusive coordinates. The common coordinates "
                        + "contribute at most their upper endpoints and the excluded coordinates have nonnegative "
                        + "grouped lower bounds. The optimum is attained by taking all common coordinates at "
                        + "the upper endpoint and all other coordinates at zero. The least-tick identity then "
                        + "reduces the comparison to the decline of the odd-radius penalty."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-row-exact-width-onset"),
                DeclarationHandle.Create(Module + ".two_row_exact_width_onset"),
                H("Least positive starting width for an even shift"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For the same two-row inclusion cover, write m for the larger exclusive size. For any "
                        + "positive even shift and positive integer starting width K, some constant integer gain "
                        + "works at every width at least K exactly when K is at least the largest odd integer "
                        + "not exceeding m. The gain can be read at a positive odd width beyond K.")),
                    Paragraph(Text(
                        "Since m+1 is at most k, the uniform onset is at most max(1, 2 floor(k/2)-1). "
                        + "The existing singleton-versus-complement margin family attains that bound with all "
                        + "left margins one, right margins (k,2,...,2), and D=2k-1. Its exact ticks and shift "
                        + "classification are given by the frozen complementary margin profile."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ComplementaryFillShift")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ComplementaryMarginOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowEvenRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "OddClassBoundaryFill"))
        ]));
}
