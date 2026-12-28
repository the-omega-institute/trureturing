using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class ReachableThresholdCoverDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedRounding/ReachableThresholdCover";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Natural thresholds characterize the nonempty upward families of reachable rectangles.",
        H("Which covers come from reachable rectangles?"),
        Blocks(
            Describe.Lean(DescribeId.Create("natural-threshold-reachable-cover"),
                DeclarationHandle.Create(Module + ".natural_threshold_iff_reachable_cover"),
                H("Natural thresholds and reachable covers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a nonempty family of rows on k axes generate all sets that contain a row. This upward family is exactly the feasible positive-set family of some reachable rectangle with k bilateral axes and distance at least k if and only if it consists of the winning sets for natural weights and a natural quota.")),
                    Paragraph(Text("From weights and quota, take each left margin to be one, each right margin to be one plus its weight, and the distance to be k plus the quota. Every axis is bilateral. Since the cover is nonempty, the full set reaches the quota, and choosing the larger margin on each axis makes the rectangle reachable.")),
                    Paragraph(Text("In the reverse direction, use the absolute bilateral margin differences as the weights. Add their total to the signed threshold, divide by two, round up, and truncate at zero to obtain the natural quota. The equivalence classifies cover realizability and leaves the least uniform odd-radius cutoff open."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoverSearch"))
        ]));
}
