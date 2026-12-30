using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class PhysicalCutoffByAxisParityDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "PhysicalCutoffByAxisParity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The odd-radius comparison has a uniform cutoff linear in the number of bilateral axes.",
        H("A linear uniform cutoff by axis parity"),
        Blocks(
            Describe.Lean(DescribeId.Create("physical-cutoff-by-axis-parity"),
                DeclarationHandle.Create(Module + ".physical_cutoff_by_axis_parity"),
                H("A uniform cutoff of twice the axis count plus two or four"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a natural number of bilateral axes k, a sufficient uniform cutoff is twice k plus four when k is odd and twice k plus two when k is even. The comparison uses a reachable target at distance at least k, an exact cover listed in full, and a designated occupied membership pattern that varies along the listing. Every other pattern changes at most twice. Each odd radius from the cutoff onward is compared to the radius four larger, using the respective least attainable ticks when both exist.")),
                    Paragraph(Text("An ordinary axis contributes the radius to a pair price when it is present in both rows, minus one when absent from both, and zero when its membership differs. In each pair class, the least slope and then the least intercept select the minimum beyond a bound on the difference of intercepts. The four real score bounds become affine after this selection. Each grid layer also gives four affine bounds after moving the final division by four outside their minimum.")),
                    Paragraph(Text("Every bound has nonnegative slope and nonpositive intercept. When comparing unequal slopes, the lower intercept bound is needed only for the larger slope. Each positive-slope grid bound has intercept at least minus twice k minus five. For odd axis counts the same bound and layer then attain the grid optimum from radius twice k plus five onward. Four steps of size four would change the real-minus-grid difference by at least eight if the slopes differed. The three-point gap bound at both endpoints rules this out. The first odd radius under the natural cutoff twice k plus four is twice k plus five. In even dimension, the two grid layers use the row-cardinality residues directly, so the positive-slope numerator intercepts are at least minus twice k minus three. The first odd radius is twice k plus three.")),
                    Paragraph(Text("The resulting sufficient cutoffs leave the least cutoff in general dimension open."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SevenAxisOddOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SixAxisAbsolutePairOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OneExceptionResidueLoss")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusOneExceptionEventual"))
        ]));
}
