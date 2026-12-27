using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdTwoGainPrivateRowsDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdTwoGainPrivateRows";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The pair-cost lower bound and complete two-change order exclude two-gain covering configurations with four or six private axes.",
        H("Two gained axes with larger private parts"),
        Blocks(
            Paragraph(Text("A dominating replacement in one anchor remains winning. A minimal winning subset must retain the common axes when its pair cost with a witness would otherwise fall below the global minimum. The bound can force retention of a private axis of the shorter witness as well. This produces a third incomparable winner between the anchors.")),
            Describe.Lean(DescribeId.Create("covering-two-gains-four-private-axes-excluded"),
                DeclarationHandle.Create(Module + ".covering_two_gains_four_private_axes_excluded"),
                H("Four private axes with two gains"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The anchors cover all k axes and share K. The witnesses share K and two distinct gains outside K. Each witness has at least one private axis, and the total number of private axes is four. At odd r≥3 and k=|K|+2r+6, both anchors have parity opposite to the first witness. If every pair of minimal winners has cost at least k+r|K|, these four rows cannot occur in a complete nonempty two-change order."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covering-two-gains-six-private-axes-small-radius-excluded"),
                DeclarationHandle.Create(Module + ".covering_two_gains_six_private_axes_small_radius_excluded"),
                H("Six private axes at radii three and five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the same covering anchors, shared core, distinct gains, pair-cost lower bound and parity premises. The total witness size is 2|K|+10 and the width is |K|+2r+8. For odd 3≤r≤5, pairing a witness against both anchors excludes a witness with only one private axis. The remaining private-axis counts are two and four, or three and three. In both splits, the placement of the gains and the anchor sizes determine which exchange applies. For unequal private counts with split gains and two equally sized anchors, the balanced short-witness exchange handles the remaining case. The global pair-cost bound and the two-change order exclude those configurations."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringExchanges")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdBalancedPrivateRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber"))
        ]));
}
