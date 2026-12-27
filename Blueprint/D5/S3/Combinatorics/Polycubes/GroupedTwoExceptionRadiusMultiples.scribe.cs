using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class GroupedTwoExceptionRadiusMultiplesDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedTwoExceptionRadiusMultiples";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sharp even-radius gap persists at odd multiples of the radius.",
        H("Parity of the gap along radius multiples"),
        Blocks(
            Paragraph(Text("At even radius the offsets vanish and the group capacities scale linearly with the radius. The real maximin therefore scales by the same multiplier. If the base gap is two, rounding both exceptional counts and optimizing the remaining interval slice would beat the exact base grid optimum whenever either rounding error were less than one half. Consequently every base optimizer has half-odd-integer counts at the two exceptional patterns.")),
            Paragraph(Text("The half-grid certificate gives an optimal vector that becomes integral at any even multiple. At an odd multiple, dividing an integral optimal vector by the multiplier would give a base optimizer with exceptional counts of odd denominator, which cannot be half-odd integers. The real optimum and each grid row score are even integers at this scale. A grid witness with gap two comes from the base grid optimizer plus the integral even-multiple part of the half-grid certificate.")),
            Describe.Lean(DescribeId.Create("grouped-gap-at-radius-multiples"),
                DeclarationHandle.Create(Module + ".grouped_gap_at_radius_multiples"),
                H("The score gap at even and odd multiples of a base radius"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix a complete nonempty cover order with two distinct designated occupied membership patterns and at most two changes for every other pattern. If at radius 2h the exact grid optimum is p and the real optimum is p plus two, then at radius 2nh, for each positive multiplier n, the real optimum is n(p+2). The grid optimum equals it when n is even and is two points lower when n is odd."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionHalfGrid")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber"))
        ]));
}
