using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class FiniteOddRadiusOnsetDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "FiniteOddRadiusOnset";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For fixed axis count, a finite window characterizes the uniform odd-radius cutoff.",
        H("A finite criterion for the uniform odd-radius cutoff"),
        Blocks(
            Describe.Lean(DescribeId.Create("uniform-physical-cutoff-finite-window"),
                DeclarationHandle.Create(Module + ".uniform_physical_cutoff_iff_finite_window"),
                H("Bounded covers and bounded radii suffice"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix k bilateral axes and a proposed natural cutoff c. Consider reachable rectangles of distance at least k with complete exact cover listings. One occupied membership pattern varies from the first row and every other pattern changes at most twice. The physical discrepancy uses the floor of the relaxed time minus the least attainable tick. The cutoff requires equal discrepancies at r and r+4 for every odd r at least c.")),
                    Paragraph(Text("The cutoff holds exactly when the grouped floor gaps agree at r and r+4 on the naturally weighted covers with bijective listings of at most 4k−2 rows, for odd r with c ≤ r < 32k+48. The grouped floor gap is the floor of half the real-minus-grid score difference. The bound restricts the starting radius r of each comparison.")),
                    Paragraph(Text("Keeping first occurrences preserves the root and all distinct rows, and cannot increase any membership-change count. Each ordinary membership pattern contributes at most two changes. With g occupied patterns, the joint ordinary membership bits therefore take at most 2g−1 distinct values along the listing. The exceptional bit can at most double the row count. Because g is at most k, the bound is 4k−2. The established tail handles the remaining radii.")),
                    Paragraph(Text("The natural-threshold representation gives exactly the reachable positive-set families needed by the criterion. The least-tick identity transfers each comparison to or from the original rectangle. The criterion establishes a finite test domain for each k. Computing the smallest valid c still requires settling those comparisons."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusOneExceptionCutoffLowerBound")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusOneExceptionEventual")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction"))
        ]));
}
