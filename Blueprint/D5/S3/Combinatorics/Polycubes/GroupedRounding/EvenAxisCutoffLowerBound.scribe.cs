using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class EvenAxisCutoffLowerBoundDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "EvenAxisCutoffLowerBound";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every uniform physical cutoff on an even number k of bilateral axes, for k at least six, is at least twice k minus six.",
        H("A five-row obstruction on six or more axes with even axis count"),
        Blocks(
            Describe.Lean(DescribeId.Create("even-axis-cutoff-lower-bound"),
                DeclarationHandle.Create(Module + ".physical_cutoff_lower_bound"),
                H("The uniform physical cutoff grows at least linearly with the even axis count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use four distinguished axes numbered zero through three, and a block of t additional axes with t even and at least two. In order, the rows contain axes 0 and 1, axes 0 and 2, axes 1 through 3, axes 0 and 3, and axis 0 with the entire block. These are the minimal winning rows for weights 2t + 3, t + 1, t + 1 and t + 1 on the distinguished axes, unit weights on the block and quota 3t + 3.")),
                    Paragraph(Text("The four distinguished membership patterns change 2, 3, 2 and 2 times, and the shared block pattern changes once. Axis one is the exception. The third and fifth rows are complements, so the real score is bounded above by zero at every radius.")),
                    Paragraph(Text("At radius 2t + 1 the labels 2t, t, t and t on the distinguished axes, with unit labels on the block, attain real score zero. The odd grid labels 2t − 1, t − 1, t − 1 and t − 1, with the same block labels, attain score minus two.")),
                    Paragraph(Text("Each grid row score is even. Nonnegative scores would force both complementary rows to have score zero. The remaining rows would force the three distinguished labels other than the label of axis zero to be at least the block aggregate X. Their odd parity and the even parity of X raise all three bounds to X + 1. The complementary equality would then force the label of axis zero to be at least 2X + 3. Since X is at least t, the radius 2t + 1 cannot accommodate that label.")),
                    Paragraph(Text("At radius 2t + 5 the weights themselves are admissible odd grid labels attaining zero. The two floor gaps are one and zero, so the finite-window criterion forces a cutoff at least 2t + 2. Setting k = t + 4 gives the even-axis lower bound. A sufficient cutoff requires a separate upper bound."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FourAxisOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusOneExceptionEventual")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "RealAxisScores"))
        ]));
}
