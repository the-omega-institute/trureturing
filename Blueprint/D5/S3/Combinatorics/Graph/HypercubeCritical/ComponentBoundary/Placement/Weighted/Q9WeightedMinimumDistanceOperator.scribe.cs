using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Weighted;

internal sealed class Q9WeightedMinimumDistanceOperatorDocument : IScribeDocumentDefinition
{
    private const string Placement =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/";
    private const string Owner = Placement + "Weighted/Q9WeightedMinimumDistanceOperator.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Independent coordinate weights force minimum-distance contact cancellation.",
        H("Contact cancellation for independent weights"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-minimum-ridge-cell-cancellation-independent-weights"),
                DeclarationHandle.Create(Owner + "minimum_distance_contact_cell_cancels_of_weights"),
                H("Signed cancellation inside each contact cell"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The ridge is a word of distinct coordinate axes, and "
                        + "every pair from the two supports is separated by at least one "
                        + "more than its length. The first vector is nonzero exactly on "
                        + "the chosen parity of the first support; the second is nonzero "
                        + "exactly on the opposite of the ridge endpoint parity in the "
                        + "second support. Each weighted image vanishes outside its "
                        + "respective support.")),
                    Paragraph(Text("The two weight assignments agree on the other active "
                        + "extensions of the ridge. They have different squared weights "
                        + "on the chosen axis. Weights on inactive axes are arbitrary.")),
                    Paragraph(Text("Compare the two exterior equations on one coordinate "
                        + "cell and on its image under the chosen flip. Applying the flip "
                        + "twice multiplies the same cell sum by each of the two squared "
                        + "weights. Their difference forces the signed contact sum to "
                        + "vanish."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Placement + "Q9MinimumDistanceOperator"))
        ]));
}
