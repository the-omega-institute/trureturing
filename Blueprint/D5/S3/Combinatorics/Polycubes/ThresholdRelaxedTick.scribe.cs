using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdRelaxedTickDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdRelaxedTick";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real and integer grouped fills have equal floored ticks in the large odd-radius range.",
        H("Floored tick equality for threshold covers at large odd radii"),
        Blocks(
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
                        "Under the same threshold, order and radius conditions, the grouped tick evaluator " +
                        "returns the floor of the real tick formula at its attained maximum, converted to a " +
                        "natural number. The distance is any natural number in this grouped formula.")),
                    Paragraph(Text(
                        "The two residue optima subtract the rounding penalties of their chosen row pairs. " +
                        "A gap of two requires unrounded minimizing pairs from both parity classes. The " +
                        "crossing and threshold obstructions rule this out in the stated range. The grid " +
                        "score has the axis-count parity, so the common offset gives an even grid numerator. " +
                        "An extra point does not change its floor after division by two."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rectangle-fill-time"),
                DeclarationHandle.Create(Module + ".large_odd_rectangle_fill_tick_relaxation"),
                H("The actual least rectangular fill time"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In the rectangular model, number the bilateral axes and assume the sign family is " +
                    "nonempty and the distance is at least the bilateral-axis count. Take the complete family " +
                    "of inclusion-minimal feasible positive sets and a two-change listing of those sets. " +
                    "At an odd radius of at least three with at most radius plus four bilateral axes, the least " +
                    "attainable fill time equals the floor of the real grouped tick formula. The weight of " +
                    "an axis is its margin gap. The floor is evaluated at an attained real maximum. Smaller " +
                    "odd radii with at least radius plus five axes are outside the result."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalHeightDual")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoverSearch"))
        ]));
}
