using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SortedCoverCutoffDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "SortedCoverCutoff";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sorted natural weights suffice for the finite odd-radius cutoff test.",
        H("Sorted weights in the finite cutoff window"),
        Blocks(
            Describe.Lean(DescribeId.Create("cutoff-window-sorted-weights"),
                DeclarationHandle.Create(Module + ".cutoff_window_sorted_weights"),
                H("Finite cutoff criterion with nonincreasing weights"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each natural axis count and cutoff, the physical cutoff holds exactly when the finite criterion holds for an inclusion antichain represented by nonincreasing natural weights and a natural quota. The row count, bijective listing, single varying exception, bounds on ordinary changes and odd-radius window are those of the minimal-cover criterion.")),
                    Paragraph(Text(
                        "Sort a threshold representation by permuting the axes. Map every row by that permutation and keep its position in the listing. Subset inclusion, row count and the quota inequality are preserved. Each occupied membership pattern maps bijectively to a pattern with the same axis count and the same membership bit at every position.")),
                    Paragraph(Text(
                        "For each radius, transport real axis labels and grouped grid labels along the corresponding bijections. This preserves the real feasible score set and the optional integer optimum, including when several axes share a pattern. The two radii in each comparison therefore give exactly the original floor gaps.")),
                    Paragraph(Text(
                        "This restricts the threshold representations that need to be considered. The admissible listings and radius comparisons must still be covered to determine a cutoff value."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "MinimalCoverCutoff")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "RealAxisScores")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick"))
        ]));
}
