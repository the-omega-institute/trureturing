using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdPairOptimaDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdPairOptima";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a complete two-change listing of minimal threshold winners and odd radius at least three, " +
        "opposite-parity minimizing pairs require at least radius plus five axes.",
        H("The radius bound for opposite-parity minimizing pairs"),
        Blocks(
            Describe.Lean(DescribeId.Create("bound-from-oppositely-nested-pairs"),
                DeclarationHandle.Create(Module + ".lower_bound_for_opposite_parity_minimal_winner_pairs"),
                H("A bound on nested pairs bounds all opposite parity optima"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural weights and quota, a complete two-change listing and odd radius at least three, assume opposite parity optimal pairs exist. Any common lower bound on the axis count that applies to oppositely nested optimal pairs then holds for this listing."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("opposite-parity-pairs-at-cost"),
                DeclarationHandle.Create(Module + ".oppositeParityPairsAtCost"),
                H("Tied pairs in opposite parity classes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Four subsets of the finite numbered axes are minimal winners for given natural " +
                    "weights and quota. The first and third rows and the second and fourth rows form " +
                    "two pairs, both with the given cost at the specified natural radius. The two rows " +
                    "within each pair have the same size parity. These parities differ between the pairs."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("radius-bound-for-minimizing-pairs"),
                DeclarationHandle.Create(Module + ".small_radius_for_opposite_parity_minimal_winner_pairs"),
                H("Opposite-parity optima force a large axis set"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Give the axes natural weights and quota. Assume a complete nonempty listing " +
                        "of minimal winners with at most two changes per axis. At odd radius at least " +
                        "three, if two pairs in opposite parity classes attain the global minimum pair " +
                        "cost, then the axis count is at least radius plus five.")),
                    Paragraph(Text(
                        "The four-point inequality bounds the sum of the sorted cyclic diagonal costs " +
                        "by the sum for either other pairing. Mixed-parity pairs cost strictly more than the common " +
                        "optimum, so the original pairs must cross. Among all such optima choose two " +
                        "pairs with maximum overlap of their unions and intersections. The allowed " +
                        "exchanges force both comparisons to be nested. Equal carriers and the " +
                        "small-axis case of unequal carriers are then excluded by the threshold obstructions."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber"))
        ]));
}
