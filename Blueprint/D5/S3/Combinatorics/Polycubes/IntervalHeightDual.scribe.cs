using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class IntervalHeightDualDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "IntervalHeightDual";
    private static readonly LibraryNoteRef Schrijver =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/schrijver2017coursecombinatorialoptimization");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A real height program with interval columns has an integral dual certificate.",
        H("Row-multiset certificates for interval height programs"),
        Blocks(
            Describe.Lean(DescribeId.Create("height-values"),
                DeclarationHandle.Create(Module + ".heightValues"),
                H("Feasible height-program scores"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On finite row and column types, each real coordinate ranges from zero to " +
                    "its real capacity. An integer matrix weights the coordinates in each row. The height plus the weighted " +
                    "sum must be at most the row's real offset. The score is the height times " +
                    "a natural coefficient plus an integer linear form in the coordinates."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("multiset-costs"),
                DeclarationHandle.Create(Module + ".multisetCosts"),
                H("Costs of row multisets"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On the same finite row and column types, choose as many rows, counting " +
                    "repetitions, as the height coefficient. Add their real offsets and pay each real capacity times the positive " +
                    "part of its integer objective coefficient minus the sum of the selected " +
                    "rows' integer entries in that column."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("interval-height-attained-duality"),
                DeclarationHandle.Create(Module + ".interval_height_attained_duality"),
                H("The real optimum equals the cost of a cheapest row multiset"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Schrijver),
                Blocks(
                    Paragraph(Text(
                        "Take a nonempty finite linearly ordered row set and a finite column type. " +
                        "Assume binary matrix entries, with the ones of each column forming an " +
                        "interval in that order, and nonnegative real capacities. Row offsets " +
                        "are real, the height coefficient is natural, and box objective " +
                        "coefficients are integers. Both " +
                        "the real maximum and the integral row-multiset minimum are attained " +
                        "and their values agree.")),
                    Paragraph(Text(
                        "Finite strong duality supplies real multipliers. Split the unrestricted " +
                        "height into two nonnegative variables to obtain the exact mass equation. " +
                        "The multiplier matrix is the transpose of the interval matrix with " +
                        "an all-ones column, augmented by signed unit slacks. Multipliers have " +
                        "an upper bound from their total mass and the slacks can be bounded " +
                        "using the integer objective coefficients. The integral box-fiber " +
                        "maximizer then supplies integral multipliers without increasing cost. " +
                        "The real capacities and offsets appear only in the dual objective."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("height-pair-of-intervals"),
                DeclarationHandle.Create(Module + ".height_pair_of_intervals"),
                H("With height coefficient two, only two rows are needed"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take the same nonempty finite row order, finite column type, binary interval " +
                    "matrix, real offsets and nonnegative real capacities. With height " +
                    "coefficient two and all coordinate coefficients " +
                    "one, some feasible height and counts attain the sum of two row offsets " +
                    "and the capacities of columns that neither row contains. This attained " +
                    "score is at most the cost for every pair. A row may be chosen twice. " +
                    "This evaluates each supplied " +
                    "interval LP in the grouped score formula. It leaves the existence " +
                    "of a two-change order and the equality of real and grid ticks for " +
                    "mixed offset parity as separate questions."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/Convexity/FiniteStrongDuality")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/ProbabilityTransport/CostCoupling"))
        ]));
}
