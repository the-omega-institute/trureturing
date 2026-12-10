using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class ArcMomentBoundaryDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/ArcMomentBoundary";
    private const string Digest = "Three spectral slots attain the exact exterior minimum of the phase residual.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Exact exterior phase residual on an arc"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("nearest-arc-residual"),
                DeclarationHandle.Create(Gid + ".nearest_arc_residual"),
                H("Three slots attain the nearest residual and constrain the support of every minimizer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a mean z=x+iy inside the unit disk and a real-part cutoff c with c<x. "
                        + "Write q=x−c, A=2qz+(1−|z|²), and H=|A|. When H≥2q, the least "
                        + "squared mismatch between the second moment and z² is (H−2q)².")),
                    Paragraph(Text(
                        "Scale each spectral weight by its real distance from c. These weights "
                        + "have mass q. The sum of their squared distances from A/H gives a "
                        + "projection bound on the residual. At equality the sum vanishes, "
                        + "so every occupied slot lies at A/H or at one of the arc endpoints. "
                        + "Conversely, for a law supported on those points the weighted "
                        + "moment is qA/H and the squared mismatch is minimal.")),
                    Paragraph(Text(
                        "A covariance inequality for A/H gives nonnegative weights on that "
                        + "direction and the two endpoints c±i√(1−c²). The weights reproduce "
                        + "the prescribed mean and their residual attains the bound."))),
                DescribeRole.Theorem))));
}
