using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class IntervalGroupedScoreDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "IntervalGroupedScore";
    private static readonly LibraryNoteRef Schrijver =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/schrijver2017coursecombinatorialoptimization");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two interval linear programs recover the grouped integer score on a two-change row path.",
        H("Global Grouped Scores from Interval Linear Programs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("all-interval-columns-totally-unimodular"),
                DeclarationHandle.Create(Module + ".all_interval_cols_tu"),
                H("Binary interval columns imply total unimodularity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Schrijver),
                Blocks(Paragraph(Text(
                    "In each column the entries are zero or one and the ones are consecutive " +
                    "in the finite row order. Every square minor then has determinant zero, " +
                    "one or minus one. This is the interval-matrix argument of Corollary 8.4c " +
                    "with the interval convention transposed."))),
                DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("grouped-best-eq-residue-max"),
            DeclarationHandle.Create(Module + ".grouped_best_eq_residue_max"),
            H("Two height residues recover the exact grouped maximin score"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Schrijver),
            Blocks(
                Paragraph(Text(
                    "List all rows of a nonempty cover in an order where each occupied membership " +
                    "pattern changes at most twice. Repeated rows are allowed. Reflect the count in " +
                    "its capacity when the pattern is absent from the root row, and absorb the " +
                    "translation into each row offset. Let B mark where membership differs from " +
                    "the root. Each column of B is an interval. With reflected counts y, the row " +
                    "score is its translated offset plus twice the sum of y minus four times its " +
                    "row of B applied to y.")),
                Paragraph(Text(
                    "Subtract the common offset parity p and divide each translated offset by two " +
                    "to obtain a_i. For e equal to zero or one, maximize four times the height t " +
                    "plus twice the sum of y plus 2e+p. Each group has capacity equal to its " +
                    "number of axes times the integer part of half the radius. The other " +
                    "constraints bound t+(By)_i by the integer floor of (a_i-e)/2. The larger of the " +
                    "two real program optima equals the original grouped integer score. Each " +
                    "program has integral maximizing coordinates.")),
                Paragraph(Text(
                    "For fixed integer counts, put q equal to the minimum of a_i minus 2(By)_i. " +
                    "The remainder of q on division by two selects the residue that recovers the " +
                    "score exactly. To pass from real program optima " +
                    "to integer coordinates, add the all-ones height column and identity slack " +
                    "columns. Sorting minor rows and taking first differences reduces interval " +
                    "columns to directed incidence, as in Schrijver's Corollary 8.4c with the " +
                    "interval convention transposed. The least rounded right-hand side minus " +
                    "the sum of capacities is feasible at any allowed counts. Raising a lower " +
                    "height to this bound improves the objective. Translate the bound to zero " +
                    "to bound the height and slacks above by the shifted right-hand sides. " +
                    "The resulting integer box fiber supplies an " +
                    "integral maximizer, using the same tight-constraint principle as Theorem 8.1.")),
                Paragraph(Text(
                    "When the original offsets agree modulo four, the translated offsets still " +
                    "agree modulo four. The parity of a at the root selects the winning residue. " +
                    "Its optimum exceeds the other by two and equals the maximum score on the " +
                    "original real count box. The proof assumes the supplied row order and makes " +
                    "no claim about an order search or solver running time."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Fourier/CharacterSelection/SignedIncidenceTotalUnimodularity"))
        ]));
}
