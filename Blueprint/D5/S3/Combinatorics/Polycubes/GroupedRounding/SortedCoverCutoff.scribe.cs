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
                        "Fix a natural axis count k and natural cutoff cut. The physical cutoff holds exactly when the grouped floor gaps at r and r+4 agree for every input satisfying the following conditions.")),
                    Paragraph(Text(
                        "The cover M is an inclusion antichain on the k axes. Its weights are nonincreasing natural numbers and its quota is natural. For every subset of axes, its weight sum reaches the quota exactly when it contains a row of M. The listing is bijective, with m+1 equal to the size of M and with at most 4k-2 rows. One designated occupied membership pattern differs from its initial bit somewhere in the listing, and each other occupied pattern changes at most twice. The starting radius r is odd and satisfies cut <= r < 32k+48.")),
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
