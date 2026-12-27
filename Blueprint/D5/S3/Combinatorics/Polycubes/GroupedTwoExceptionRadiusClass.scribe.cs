using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class GroupedTwoExceptionRadiusClassDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedTwoExceptionRadiusClass";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a fixed even-radius two-exception cover, the positive even radii with a two-point gap form either the empty set or the odd multiples of one even radius.",
        H("The even radii with a two-point rounding gap"),
        Blocks(
            Describe.Lean(DescribeId.Create("period-of-two-point-gaps"),
                DeclarationHandle.Create(Module + ".gap_period"),
                H("A single radius determines all positive even two-point gaps"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a finite cover, a complete nonempty row order and two distinct occupied membership patterns. All other patterns change at most twice between adjacent rows. Let the attained real optimum at radius two be a. The real optimum at radius twice h is h times a.")),
                    Paragraph(Text("A two-point gap forces the real optimum to be an even integer. If this ever occurs, take the least positive d for which d times a is an even integer. Division with remainder proves that every admissible half-radius is a multiple of d. At radius twice d the real optimum and grid optimum are both even integers. The tight-row theorem bounds their difference between zero and two, so the gap is either zero or two.")),
                    Paragraph(Text("If the gap at radius twice d is zero, scaling an integer optimizer preserves optimality at every positive multiple. If there is a two-point gap at radius twice d, the radius-multiple law gives a gap of two exactly at its positive odd multiples."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionRadiusMultiples")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionTightRows"))
        ]));
}
