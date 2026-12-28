using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class OddRadiusOneExceptionEventualDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Directory + "GroupedRounding/";
    private const string Module = Grouped + "OddRadiusOneExceptionEventual";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With one varying exceptional membership pattern, the odd-radius score gap and timing discrepancy repeat every four radii above a uniform linear threshold.",
        H("The odd-radius period and a uniform threshold with one exceptional pattern"),
        Blocks(
            Describe.Lean(DescribeId.Create("grouped-grid-threshold-real-feasibility"),
                DeclarationHandle.Create(Module + ".grid_threshold_real"),
                H("Every attainable grid threshold is feasible in the real box"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A complete cover listing identifies a grid score with reflected integer counts. Cast the counts to the real box and undo the root reflection to obtain a witness for the same real threshold."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("one-exception-grouped-period-bound"),
                DeclarationHandle.Create(Module + ".grouped_gap_mod_four_above"),
                H("The exact score gap repeats on odd radii from 32k+48"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a complete nonempty row listing on k axes and a designated occupied membership pattern that differs from the root somewhere in the listing. Every other occupied pattern changes at most twice. The difference between the real and grid optima at any odd radius r at least 32k+48 equals the difference at r+4.")),
                    Paragraph(Text("For each odd residue class modulo four, the pair costs are affine in the number of four-radius steps. The intercepts are bounded in absolute value by 3k+4. An integer slope difference of at least one outweighs the difference of any two intercepts once the parameter reaches twice the intercept bound. This applies to all three pair classes. The even pair slopes make the half-average slope integral, so its floor affects only the intercept.")),
                    Paragraph(Text("Clipping and taking the maximum over the integer residues preserve affine behavior by 8k+12 four-radius steps. A grid score is feasible in the real box, and the real score exceeds the grid optimum by at most three. A bounded difference between the two affine tails forces equal slopes."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("one-exception-physical-grouped-gap"),
                DeclarationHandle.Create(Module + ".physical_gap_eq_grouped_gap"),
                H("The physical floor discrepancy equals the grouped floor gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a complete feasible cover of the positive-set family of a rectangle. Identify the k axes of the cover with the bilateral axes, require a nonempty sign family and distance at least k, and use the least attainable tick at width r+1.")),
                    Paragraph(Text("At any radius r, the integer timing equation writes the exact grid numerator as twice the least tick. Subtracting that tick from the floored real time gives the floor of half the real-minus-grid grouped score. The identity needs no conditions on the order of membership changes."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("one-exception-rectangle-period-bound"),
                DeclarationHandle.Create(Module + ".physical_floor_mod_four_above"),
                H("The real-floor delay repeats with the same threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use a reachable wall-free rectangle with distance at least the number k of bilateral axes. Match the numbered axes to those bilateral axes. Each row must be feasible and every feasible positive set must contain a row. Keep the complete row listing and one varying exception conditions.")),
                    Paragraph(Text("The least attainable tick exists at each width r+1. The integer timing identity identifies twice that tick with the grid-score numerator. Replacing the grid optimum by the real optimum and flooring adds the floor of half the score difference. The resulting error is unchanged from r to r+4 at every odd r at least 32k+48."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OneExceptionOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OneExceptionResidueLoss")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ComplementaryFillShift")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FillTimePeriodicity"))
        ]));
}
