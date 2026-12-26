using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdRelaxedTickDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdRelaxedTick";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A complete two-change listing of minimal threshold winners gives equal real and grid floored ticks " +
        "at odd radius at least three with at most radius plus four axes.",
        H("Floored tick equality for threshold covers at large odd radii"),
        Blocks(
            Describe.Lean(DescribeId.Create("axis-change-bound"),
                DeclarationHandle.Create(Module + ".axis_changes_of_group_changes"),
                H("The group change bound applies to every axis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An axis belongs to an occupied group determined by its membership column. Its adjacent changes are the same as the changes of that group in the given listing."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("floor-from-pair-exclusion"),
                DeclarationHandle.Create(Module + ".threshold_equal_floored_tick_of_pair_exclusion"),
                H("The real score gives the exact floor when opposite optima are excluded"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assume a complete two-change listing of minimal threshold winners at odd radius. If optimal pairs of opposite row-size parity cannot coexist, the real grouped score attains a maximum and gives the exact floored tick."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("least-raw-pair"),
                DeclarationHandle.Create(Module + ".continuous_grouped_max_is_least_raw_pair"),
                H("The real grouped score from a row pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take a finite cover of subsets of a finite numbered axis set, a nonempty row listing, " +
                    "and an odd radius. In each occupied membership column allow at most two adjacent changes. " +
                    "The real grouped score has an attained integer maximum. It is the least, over pairs of " +
                    "listed rows including repeated rows, of their union size plus radius times their " +
                    "intersection size minus the number of axes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("score-gap-at-most-one"),
                DeclarationHandle.Create(Module + ".large_odd_threshold_grouped_score_gap_at_most_one"),
                H("The relaxed score can gain at most one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Give the axes natural weights and a natural quota. Take a nonempty complete listing " +
                    "of the minimal winning sets with at most two adjacent changes per occupied membership " +
                    "column. For odd radius at least three with at most radius plus four axes, the integer " +
                    "evaluator returns a score, the real maximum is an integer, and the real score lies " +
                    "between the grid score and the grid score plus one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("equal-floored-ticks"),
                DeclarationHandle.Create(Module + ".large_odd_threshold_equal_floored_tick"),
                H("Real and grid scores give the same floored tick"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Under the same threshold, order and radius conditions, let s be an attained real " +
                        "maximum, r the radius, k the axis count and D any natural distance. The grouped tick " +
                        "evaluator returns the floor of (2(r + 1)D − kr + s) / 2 converted by Int.toNat.")),
                    Paragraph(Text(
                        "The two residue optima subtract the rounding penalties of their chosen row pairs. " +
                        "A gap of two requires unrounded minimizing pairs from both parity classes. The " +
                        "crossing and threshold obstructions rule this out in the stated range. The grid " +
                        "score has the axis-count parity, so the common offset gives an even grid numerator. " +
                        "An extra point does not change its floor after division by two."))), DescribeRole.Theorem),
            Paragraph(Text(
                "For a rectangle, let k be the bilateral-axis count, take D ≥ k and assume a nonempty sign " +
                "family. Number the bilateral axes and use their nonnegative margin gaps as weights. The " +
                "sign threshold h is twice D minus the base capacity, so the natural quota is the " +
                "Int.toNat conversion of floor((h + total weight + 1) / 2). Every feasible positive set " +
                "contains an inclusion-minimal feasible set. A complete two-change listing of these minimal " +
                "sets therefore supplies the inclusion cover required by rectangle_tick_eq. For a least " +
                "attainable tick n at width r + 1 and distance D, the grouped evaluator returns n. In the " +
                "stated radius range this identifies n with the same floor converted by Int.toNat. " +
                "The odd-radius range 3 ≤ r ≤ k − 5 remains outside this argument."))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalHeightDual")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "OddClassBoundaryFill"))
        ]));
}
