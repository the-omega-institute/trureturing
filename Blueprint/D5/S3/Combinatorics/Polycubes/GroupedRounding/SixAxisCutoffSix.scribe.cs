using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SixAxisCutoffSixDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "SixAxisCutoffSix";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A uniform physical cutoff of six suffices under the one-exception hypotheses on six bilateral axes.",
        H("The six-axis cutoff at six"),
        Blocks(
            Describe.Lean(DescribeId.Create("six-axis-cutoff-six"),
                DeclarationHandle.Create(Module + ".six_axis_cutoff_six"),
                H("Six suffices for the six-axis cutoff"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Sort the natural weights in nonincreasing order. A mask whose prefix counts are at least those of a winning mask must also win. Enumerating the upward-closed families in this order covers every sorted threshold family. Taking inclusion-minimal masks recovers the cover used in the cutoff test.")),
                    Paragraph(Text("With a varying exceptional pattern, each pair price is affine in the odd radius in each residue layer. There are at most five regular axes. The constant term of a grid price lies between minus seven and zero, including both parity corrections. From radius seven, a pair with lexicographically least slope and constant term attains the minimum throughout the comparison interval.")),
                    Paragraph(Text("The two progressions run from 7 to 243 and from 9 to 241 in steps of four. Their endpoints certify a common active real bound and a common attaining grid layer, with a bound excluding the next integer score in each grid layer. Affine interpolation then gives a constant floor gap within each of these two progressions. The finite-window theorem extends those comparisons to the required physical period.")),
                    Paragraph(Text("The physical theorem assumes nonempty feasible vectors, target distance D at least six, an exact cover indexed by the six bilateral axes, and a row listing that includes every cover row. One exceptional occupied pattern varies, and every other occupied pattern changes at most twice. At odd radii r at least seven, compare the physical gaps at the least attainable ticks for r and r plus four, whenever both ticks exist."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiveAxisFirstOddComparison")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SixAxisAbsolutePairOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SixAxisEndpointArithmetic")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SortedCoverCutoff"))
        ]));
}
