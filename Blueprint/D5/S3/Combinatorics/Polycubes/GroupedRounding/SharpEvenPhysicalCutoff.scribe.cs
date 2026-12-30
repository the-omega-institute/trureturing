using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SharpEvenPhysicalCutoffDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "SharpEvenPhysicalCutoff";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The physical four-radius comparison has a sharp uniform cutoff for even axis counts.",
        H("The least cutoff on an even number of axes"),
        Blocks(
            Describe.Lean(DescribeId.Create("sharp-even-least-cutoff"),
                DeclarationHandle.Create(Module + ".sharp_even_least_cutoff"),
                H("Twice the axis count minus six is the least cutoff"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let k be even and at least six. For a reachable wall-free rectangle at distance at least k, consider an exact cover with a complete row listing. One occupied membership pattern must vary and each other pattern may change at most twice. For each eligible odd radius, compare the floored timing errors at that radius and four larger when both least attainable ticks exist. The least natural cutoff that works uniformly is twice k minus six. In particular, the eight-axis cutoff is ten.")),
                    Paragraph(Text("Reduce the cover to its inclusion-minimal rows. Separate the rows by membership in the exceptional block. In each pair class, first minimize the ordinary overlap and then maximize the deficit, which counts ordinary absences and the grid residue losses. The same three overlap counts determine the candidate slopes in the real and both grid optimizations.")),
                    Paragraph(Text("When both classes have at least two rows, a minimizing same-class pair consists of distinct rows. Incomparability leaves at least two differences in such a pair and at least one in a mixed pair. This sharpens the intercept bounds. The only two potential reversals with a one-unit slope gap would force saturated deficits. The corresponding supports force an incompatible mixed or same-class minimum. If a class has only one row, the mixed bound dominates both that class's diagonal bound and the combined bound.")),
                    Paragraph(Text("At the first eligible odd radius, twice k minus five, one can choose a minimizing bound with the same slope in all three optimizations. Shifting the radius by four gives the same score increment for the real optimum and the rounded grid optimum. The even-axis lower-bound family makes any smaller cutoff fail. This sharpness statement concerns the physical floor gap with one exceptional mode and even axis count."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "EvenAxisCutoffLowerBound")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "MinimalCoverCutoff")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "PhysicalCutoffByAxisParity"))
        ]));
}
