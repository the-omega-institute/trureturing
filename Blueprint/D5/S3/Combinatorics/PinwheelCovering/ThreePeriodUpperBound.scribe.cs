using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PinwheelCovering;

internal sealed class ThreePeriodUpperBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PinwheelCovering/ThreePeriodUpperBound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Three-Period Upper Bound.",
        H("The Three-Period Upper Bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("three-period-threshold"), DeclarationHandle.Create(Prefix + "three_period_threshold"),
                H("Density 13/12 for Three Distinct Periods"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every finite family of positive integer periods with at most three distinct values and density at least 13/12 covers every integer slot. When the second period is at least 12, one balanced fold brings the problem to the density-one bound for two periods. For smaller second periods, two prefixes use exact composition of the ceilings. An affine estimate handles tail periods at least 45 in the other folding cases, and a finite check handles their shorter tail periods. The three exceptional prefixes use one free slot per cycle in the words of lengths 7, 9 and 10 from Jalan, Proposition 6.2. https://arxiv.org/html/2612.00099v1#S6"))),
                DescribeRole.Theorem))));
}
