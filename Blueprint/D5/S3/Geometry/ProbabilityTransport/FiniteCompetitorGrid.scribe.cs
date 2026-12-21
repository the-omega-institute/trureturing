using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class FiniteCompetitorGridDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/FiniteCompetitorGrid";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Between successive carrier points, a signed survival correction is affine in the threshold.",
        H("Finite competitor grid on an atomic carrier"),
        Blocks(Describe.Lean(
            DescribeId.Create("is-min-on-iff-finite-carrier-knots"),
            DeclarationHandle.Create(Gid + ".isMinOn_iff_finite_carrier_knots"),
            H("Checking a band minimum at the carrier knots"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take an integrable signed profile on a measure carried by finitely many "
                    + "positive times. The threshold band is closed and nonnegative. A proposed "
                    + "threshold in the band minimizes the correction exactly when its value "
                    + "is at most the value at both band endpoints and every interior carrier knot.")),
                Paragraph(Text(
                    "Between two successive test points, each carrier time is at or below "
                    + "the lower point or at or above the upper point. Its truncated linear "
                    + "kernel is therefore affine throughout that gap. Integrating against the "
                    + "profile gives a convex combination of the correction values at the two test "
                    + "points. The test points depend only on the carrier and the band."))),
            DescribeRole.Theorem))));
}
