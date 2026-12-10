using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class WalshVarianceTradeoffDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/WalshVarianceTradeoff";
    private const string Digest = "A shared four-mode Walsh readout has a sharp weighted variance bound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Sharp variance bound for a four-mode Walsh readout"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-walsh-variance"),
                DeclarationHandle.Create(Gid + ".sharp_walsh_variance"),
                H("Two Walsh contrasts share a sharp second-moment bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use real coordinates u, y, z, v of squared norm at most one for the constant mode, two signs "
                        + "and their product. The sum of the two squared sign expectations is "
                        + "4((uy+vz)²+(uz+vy)²). Write S=y²+z².")),
                    Paragraph(Text(
                        "The sign of uv determines whether to bound the expression by 4S(u+v)² "
                        + "or 4S(u−v)². A sum of squares and a nonnegative norm slack give (16v²+40S)/9. "
                        + "Summing with nonnegative weights transfers the pointwise bound "
                        + "to the two supplied moment budgets.")),
                    Paragraph(Text(
                        "The real unit vector (3,1,1,1)/√12 attains the bound at every "
                        + "nonnegative budget scale. Increasing the weight raises the weighted "
                        + "value in proportion to that scale.")),
                    Paragraph(Text(
                        "The norm bound matters because the score is quartic and the "
                        + "moments are quadratic. With mass one and S=1/6, setting both u² and v² "
                        + "to 5/12 with u=v>0 and y=z exceeds the bound if the v² budget is dropped. "
                        + "At scale zero, a vector with u²=y²=1/2 and v=z=0 violates the bound "
                        + "if the S budget is dropped. Signed weights can cancel moments while "
                        + "preserving a positive score."))),
                DescribeRole.Theorem))));
}
