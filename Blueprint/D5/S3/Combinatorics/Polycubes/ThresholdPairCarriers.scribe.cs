using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdPairCarriersDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdPairCarriers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Threshold weights and a two-change row order obstruct prescribed intersections and unions.",
        H("Unions and intersections of optimal threshold row pairs"),
        Blocks(
            Describe.Lean(DescribeId.Create("nested-carrier-cardinality"),
                DeclarationHandle.Create(Module + ".card_pair_optima_of_nested_carriers"),
                H("The exchange rate between the two carriers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For equal-cost pairs with oppositely nested carriers, the number of axes gained by the union is the radius times the number lost from the intersection."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singleton-carriers-obstruction"),
                DeclarationHandle.Create(Module + ".singleton_carriers_impossible"),
                H("One-axis changes give the twinned-row obstruction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take a complete nonempty listing of minimal winners with at most two adjacent " +
                    "changes per axis. Suppose two row pairs have oppositely nested unions and intersections, " +
                    "the first pair's intersection adds one axis to the second intersection, and each row " +
                    "of the first pair has one axis outside the other. Each of the two anchor rows has size " +
                    "parity opposite to the first row. The first pair would then give twinned minimal winners " +
                    "over the second intersection, a configuration forbidden in the common row order."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("carrier-cost"), DeclarationHandle.Create(Module + ".carrierCost"),
                H("Cost of two rows"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For two subsets of the finite numbered axes and a natural radius, add their union size " +
                    "to the radius times their intersection size."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("carrier-overlap"), DeclarationHandle.Create(Module + ".carrierOverlap"),
                H("Agreement between two pairs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For two pairs of subsets of the finite numbered axes, count the axes in both pair " +
                    "unions and add the number in both pair intersections."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("equal-carriers-impossible"),
                DeclarationHandle.Create(Module + ".equal_pair_carriers_impossible"),
                H("Equal unions and intersections are impossible"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Give the finite axes natural weights and a quota. Under a complete nonempty listing " +
                    "of the minimal winning sets with at most two changes per membership column, there " +
                    "cannot be four distinct minimal winners whose opposite pairs have the same union " +
                    "and the same intersection. The common core and four disjoint nonempty blocks " +
                    "would otherwise force two losing sets with the same total weight as two winning sets."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("heavier-axis-overlap"),
                DeclarationHandle.Create(Module + ".stronger_axis_increases_carrier_overlap"),
                H("A weight-improving exchange preserves the optimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At positive radius, let the first pair be globally minimizing among minimal winners. " +
                    "Replace one axis of its first row by an absent axis with at least as much weight. " +
                    "Require one of two cases. Both axes are absent from the second row, with the " +
                    "removed axis outside the other pair's union and the new axis inside it. Or both " +
                    "axes belong to the second row, with the removed axis outside the other pair's " +
                    "intersection and the new axis inside it. " +
                    "Then the replacement row is again minimal winning, with unchanged size and cost, " +
                    "and the two pairs' overlap increases by one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nested-carrier-boundary"),
                DeclarationHandle.Create(Module + ".threshold_narrow_radius_for_nested_pair_gap"),
                H("The axis count for oppositely nested pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under a complete nonempty two-change listing of minimal winners, take four " +
                    "minimal winning rows, with distinct rows in the first pair. The first union is " +
                    "contained in the second union and the second intersection is a proper subset of " +
                    "the first intersection. Suppose the pair costs agree, the first pair has equal " +
                    "row-size parities, and both rows of the second pair have the opposite parity. " +
                    "For each natural radius at least three, there are at least radius plus five axes."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber"))
        ]));
}
