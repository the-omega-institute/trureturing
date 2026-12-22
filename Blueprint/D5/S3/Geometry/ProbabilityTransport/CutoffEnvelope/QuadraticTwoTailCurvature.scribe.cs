using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class QuadraticTwoTailCurvatureDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticTwoTailCurvature";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The curvature of the quadratic slope envelope records the movement of both removal tails.",
        H("Slope curvature with two interior cutoff points"),
        Blocks(Describe.Lean(
            DescribeId.Create("quadratic-two-tail-curvature"),
            DeclarationHandle.Create(Gid + ".quadratic_two_tail_curvature"),
            H("Fixed mass and equal deficit determine the local curvature"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "On [−1,1], take the readout −t² and a cap with continuous positive Lebesgue "
                    + "density f. At slope b, suppose the strict removal tails have total mass B "
                    + "and two interior endpoints L < R with L + R = −b. There are cutoff "
                    + "functions that equal L and R at b. At each nearby slope z, their values "
                    + "are still strictly ordered interior points, sum to −z, and cut off "
                    + "tails of total mass B under the same cap. The second derivative of the envelope at b is "
                    + "B/2 + (R−L)f(L)f(R)/(f(L)+f(R)).")),
                Paragraph(Text(
                    "The density primitive determines the right endpoint from the left and the "
                    + "fixed middle mass. Inverting the negative sum of the endpoints then "
                    + "gives their motions as the slope varies. The two one-sided derivatives "
                    + "agree because the strict cutoff has mass B and the quadratic maximum "
                    + "is unique. Differentiating the first moment of the two tails gives the "
                    + "second term. The stationary addition contributes B/2.")),
                Paragraph(Text(
                    "The hypotheses require two distinct endpoints in the interior of the carrier. "
                    + "Such a pair leaves positive mass between the endpoints, so a budget equal to "
                    + "the entire cap mass cannot have this pair. "
                    + "For a unit budget and slope zero, the endpoints −1/2 and 1/2 give "
                    + "curvature 1 for density 1 and 31/32 for density 1+t/2."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-tail-moment-nonnegative"),
                DeclarationHandle.Create(Gid + ".movingTailMomentNonneg"),
                H("A positive upper density suffices for the moving tail moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let f be continuous on ℝ, with f(L)≥0 and f(R)>0, and set b=−(L+R). "
                    + "For any budget parameter B the endpoint functions are continuous at b, "
                    + "take the values L and R there, and at nearby slopes z their sum is −z "
                    + "and the integral between them stays fixed. The primitive has a local "
                    + "inverse at R, and the sum map remains regular when f(L)=0. "
                    + "Take the oriented interval integrals of t f(t) from −1 to the left "
                    + "endpoint and from the right endpoint to 1. The derivative at b of "
                    + "their sum plus Bz/2 is B/2 + (R−L)f(L)f(R)/(f(L)+f(R))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("interior-curvature-nonnegative"),
                DeclarationHandle.Create(Gid + ".interiorCurvatureNonneg"),
                H("Local curvature allows a zero density at the lower cutoff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let f be continuous and nonnegative on ℝ and let C be the cap with "
                    + "Lebesgue density f on [−1,1]. Assume −1<L<R<1, f(R)>0, L+R=−b, "
                    + "and take B to be the cap mass of the tails [−1,L) and (R,1]. "
                    + "The nearby interior cutoff functions are continuous at b, agree "
                    + "there with L and R, retain mass B and sum to the negative of the slope. "
                    + "At b the envelope has second derivative "
                    + "B/2 + (R−L)f(L)f(R)/(f(L)+f(R)), also when f(L)=0."))),
                DescribeRole.Theorem))));
}
