using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Convexity;

internal sealed class CenteredBoxGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The centered bilinear gap for two coordinate boxes has an attained minimum found by comparing two scalar values.",
        H("Exact centered gap for two coordinate boxes"),
        Blocks(
            Paragraph(Text("One box places a distinguished coordinate in the upper interval and all other "
                + "coordinates in the lower interval. The other box uses a different distinguished coordinate. "
                + "The closed intervals are ordered and may touch or have zero width. The gap compares "
                + "the centered inner products of a vector from the first box with independent vectors "
                + "from each box, multiplied by the number of coordinates.")),
            Describe.Lean(DescribeId.Create("centered-box-scalar-candidates"),
                DeclarationHandle.Create("D5/S3/Analytic/Convexity/CenteredBoxGap.lower_bound_and_attainment"),
                H("Attained scalar candidates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix the competing coordinate of the first vector at the upper endpoint "
                        + "of the lower interval. A candidate is specified by one of the two upper-interval "
                        + "endpoints and how many of the remaining coordinates are assigned the lower endpoint. "
                        + "Every candidate is attained, and a real number bounds the gap uniformly from below "
                        + "exactly when it bounds every candidate from below.")),
                    Paragraph(Text("Let w be the lower interval width, g the gap between intervals, e the upper "
                        + "interval width, and m the number of coordinates other than the two distinguished ones. "
                        + "For upper endpoint offset p and lower endpoint count L, the value is "
                        + "(ng − mw)p − 2Lw² − (e + (2(m − L) + 1)w) max(0, Lw − p).")),
                    Paragraph(Text("For fixed comparison vectors, the centered score is linear in the first "
                        + "vector, so its corner bounds extend to the box by convexity. At a corner, "
                        + "the other vectors can be optimized coordinate by coordinate. A first vector "
                        + "with the competing coordinate at the bottom can be replaced by a corner whose "
                        + "competing coordinate is at the top and whose optimized gap is no larger. The count either stays fixed or increases by one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("centered-box-sharp-minimum"),
                DeclarationHandle.Create("D5/S3/Analytic/Convexity/CenteredBoxGap.sharp_minimum"),
                H("Two-value minimum and one-value positivity test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At each upper-interval endpoint there is an optimal count. If the "
                        + "endpoint measured from the top of the lower interval is at least the lower "
                        + "width times the number of remaining coordinates, use that full count. Otherwise "
                        + "choose any integer from zero to m nearest to (2p + e + (2m + 3)w)/(4w). "
                        + "The smaller of the two resulting values is attained and is the exact minimum.")),
                    Paragraph(Text("A strict bound holds everywhere exactly when it lies below this "
                        + "minimum. To test strict positivity it suffices to use the lower endpoint of "
                        + "the upper interval. A positive minimum at that endpoint forces all candidate "
                        + "values to be nondecreasing as the high coordinate increases."))),
                DescribeRole.Theorem)),
        []));
}
