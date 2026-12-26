using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class GroupedFillTickDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedFillTick";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An integer score table recovers the earliest full tick from a supplied feasible cover.",
        H("Evaluating the Exact Fill Tick from Cover Rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("row-sign"),
                DeclarationHandle.Create(Module + ".rowSign"),
                H("The signed row coefficient"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A listed row receives coefficient one if it occurs in the supplied membership pattern and negative one otherwise."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sum-axes-at"),
                DeclarationHandle.Create(Module + ".sum_axesAt"),
                H("Occupied patterns partition the numbered axes"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any family of subsets of the finite numbered axes, the sum of the numbers of axes in each occupied membership pattern equals the total number of axes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rectangle-tick-eq"),
                DeclarationHandle.Create(Module + ".rectangle_tick_eq"),
                H("The grouped score table returns the least attainable tick"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a reachable wall-free whole-block rectangle with nearest distance at least "
                        + "the bilateral-axis count. Supply a nonempty cover of feasible positive sets "
                        + "that includes a subset of every feasible positive set in the given axis "
                        + "numbering. The evaluator takes an enumeration that includes every cover row.")),
                    Paragraph(Text(
                        "The least aggregate in a membership group is its size times the radius parity. "
                        + "Add twice a bounded integer to this aggregate. The signs of the group in "
                        + "the enumerated rows form a column. The row-score vector is a fixed parity "
                        + "offset plus twice a sum of permitted column multiples.")),
                    Paragraph(Text(
                        "Start the table at zero. A group update counts reachable predecessors along "
                        + "its signed column in a sliding window. The first row coordinate orders "
                        + "the cells so the preceding count is available in either direction. "
                        + "A positive count marks a reachable point. Maximizing the minimum row score "
                        + "over these points gives the original parity-grid optimum.")),
                    Paragraph(Text(
                        "The least-tick identity converts the optimum to the returned tick. For k axes "
                        + "and m enumerated rows, the table contains one entry per integer point in "
                        + "the m-coordinate box of radius k times the integer part of half the radius. "
                        + "Each group scans exactly that many cells, independently of its window length. "
                        + "Arithmetic bit complexity and measured running time are separate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("four-singletons-tick-two"),
                DeclarationHandle.Create(Module + ".four_singletons_tick_two"),
                H("Four singleton rows return tick seven at width two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The supplied cover of four axes contains each singleton. The coarse distance "
                        + "is five and the radius is one. Left margins one and right margins two give "
                        + "unit gaps and quota one, so the four singletons are precisely the minimal "
                        + "feasible sets. All parity aggregates are one. Every row score is minus two, "
                        + "and the tick formula gives seven."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "MembershipParityFill")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ComplementaryFillShift")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoverSearch"))
        ]));
}
