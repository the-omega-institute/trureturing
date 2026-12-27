using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdOddRadiusTickDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdOddRadiusTick";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complete two-change threshold orders determine the exact grouped tick at odd radius.",
        H("Floored ticks at odd radius"),
        Blocks(
            Paragraph(Text("At radius one, a pair costs the sum of its row sizes. Comparing with the diagonal pairs shows that every row in a globally minimum pair has minimum size. Thus two such pairs cannot have opposite row-size parity.")),
            Paragraph(Text("For odd radius at least three, a global tie between opposite-parity pairs reduces to nested carriers. If the larger union misses an axis, restrict the minimal-winner order to rows avoiding it and induct on the number of axes. If the anchors cover every axis, their common part is contained in both witnesses. The two witnesses are incomparable in the order given by inclusion of their symmetric differences from either anchor. Comparability would make two mixed costs sum to the tied costs, although each mixed cost is strictly larger by parity.")),
            Paragraph(Text("If both anchors have a spare axis outside the union of the witnesses, exchanging the lighter spare axis for the heavier produces a winning row. A minimal winner inside it retains the common part by the pair-cost bound and gives a third incomparable row. Thus some anchor lies inside the witness union. On that anchor, at least one witness has exactly one private axis, by minimality and the same-side private-axis exchange. If z shared gains lie outside the anchor, the mixed-cost lower bound and the tied cost give z+(r−1)z≤r−1. Hence all gains lie in that anchor. With at least two gains, both witnesses have at least two private axes and the common-core exchange excludes the tie. One gain uses the one-axis exchange.")),
            Describe.Lean(DescribeId.Create("threshold-equal-floored-tick-at-odd-radius"),
                DeclarationHandle.Create(Module + ".threshold_equal_floored_tick_at_odd_radius"),
                H("Equal floored ticks at odd radius"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take natural weights and quota and a complete nonempty list of minimal winners with at most two changes per axis. For any number k of axes and any odd radius r, the real grouped score has a greatest value s and the grouped evaluator returns the natural conversion of the floor of (2(r+1)D−kr+s)/2 for natural distance D. In a wall-free rectangle, weights are the absolute bilateral margin gaps, with the larger margin aligned to the positive sign and the right margin chosen at a tie. The quota is the nonnegative part of the ceiling of (2D − base capacity + total gap weight)/2. Every feasible positive set contains a minimal winner. If feasible signs exist, D≥k, the prescribed order is supplied and width r+1 has an attainable tick at distance D, the grouped evaluator gives the least attainable tick."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringOneGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringTwoGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringExchanges")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdExtendedTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdRelaxedTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick"))
        ]));
}
