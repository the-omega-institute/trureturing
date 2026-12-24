using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang;

internal sealed class Q9IntegerBallObstructionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallObstruction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An integer obstruction to the least-weight modular difference in the nine-cube",
        H("The quartet and its one-coordinate replacements"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-integer-ball-obstruction"),
                DeclarationHandle.Create(Module + ".normalized_weight21_obstruction"),
                H("The five-facet rule excludes the centered difference"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "In the ordered frame, the modular difference is supported on the quartet "
                        + "of the first four axes and its twenty one-axis replacements. At an occupied "
                        + "position of this difference, the normalized integer change is one or minus two.")),
                    Paragraph(Text(
                        "The mixed signed rows equate the four normalized changes for any one outer axis. "
                        + "The pure row forces at least one such group to change by minus two. Its four "
                        + "positions are then occupied in both fillings, and the center changes as well. "
                        + "At least one filling consequently occupies all five facets of the quintet "
                        + "formed by the center and that outer axis."))),
                DescribeRole.Theorem)),
        []));
}
