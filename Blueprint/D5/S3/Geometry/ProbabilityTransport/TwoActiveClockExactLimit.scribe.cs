using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class TwoActiveClockExactLimitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/TwoActiveClockExactLimit.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local chord derivatives determine the leading constant of the minimum certificate count.",
        H("The leading constant for two active clock cells"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("minimum-count-exact-limit"),
                DeclarationHandle.Create(Prefix + "minimum_count_exact_limit"),
                H("The exact limit of the normalized minimum count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Keep gain one, rates one and six, spacing log(5/4), and the closed window "
                        + "[51/25,41/20]. For rate n let f_n(z) = z^n/4 - z^(-n). At a common offset z "
                        + "the hull contains zero and the two response vertices with coordinates f_n(z) "
                        + "and f_n(5z/4). In coordinates (x,y-Mx), with M=(5/4)^6, let H(a,b) be the "
                        + "height at x=16 of the chord through the slow vertex at a and fast vertex at b. "
                        + "Write h(t)=H(t,t), and let the interior maximizer zStar attain q=h(zStar).")),
                    Paragraph(Text(
                        "The count N(epsilon) is the minimum number of closed intervals needed to cover "
                        + "the window, allowing overlap, with one signed linear functional on each interval "
                        + "strictly separating the observation (16,16M+q+epsilon) from all hulls there. "
                        + "Let beta be the derivative of H(zStar,b) at b=zStar. Let kappa be minus "
                        + "half the second derivative of h at zStar. The theorem proves both are positive. "
                        + "As the clearance approaches zero from above, sqrt(epsilon) N(epsilon) tends "
                        + "to pi times beta divided by sqrt(kappa).")),
                    Paragraph(Text(
                        "On a small closed neighborhood of zStar, the fast partial derivative is positive "
                        + "and the slow partial derivative is negative. On a subinterval [a,b] their signs "
                        + "make H(a,b) the maximal mixed chord height. The fast ray lies below the observation. "
                        + "If the mixed chord reaches the observation, the slow vertex at a, the fast vertex "
                        + "at b, and zero form a triangle containing it. A strict separator requires H(a,b) "
                        + "to lie strictly below the observation. This condition also suffices because all "
                        + "mixed chords lie below it and the slopes admit one common strict weight.")),
                    Paragraph(Text(
                        "For any sufficiently small positive tolerance eta, take the neighborhood small "
                        + "enough to bound the diagonal deficit by the squared displacement times "
                        + "kappa minus or plus eta. The fast derivative is within eta of beta. For the "
                        + "lower count bound use a coordinate with derivative reciprocal to epsilon plus "
                        + "the squared displacement times kappa plus eta. A certified interval has coordinate "
                        + "length less than one divided by beta minus twice eta. Clipping to the neighborhood "
                        + "and subadditivity of interval length make the bound valid for overlapping covers. "
                        + "For the upper count bound use kappa minus eta. Equal steps with length at most "
                        + "one divided by beta plus three times eta satisfy the strict separator test.")),
                    Paragraph(Text(
                        "The rest of the original window admits a cover of bounded size at fixed neighborhood "
                        + "radius, independent of clearance. In each arctangent coordinate, the neighborhood "
                        + "width multiplied by sqrt(epsilon) tends to pi divided by the square root of its "
                        + "quadratic coefficient. The finite exterior count and rounding disappear at this "
                        + "scale. Sending eta to zero gives the stated limit. For a prescribed prime window, "
                        + "the two active response curves and the dormant cell must occur in the same model."))),
                DescribeRole.Theorem))));
}
