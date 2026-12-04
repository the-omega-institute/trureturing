using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class TwoActiveClockClearanceScalingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/TwoActiveClockClearanceScaling.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum number of strict closed-interval certificates grows as the inverse square root of the clearance.",
        H("Clearance and interval counts for two active clock cells"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("minimum-count-sqrt-bounds"),
                DeclarationHandle.Create(Prefix + "minimum_count_sqrt_bounds"),
                H("Reciprocal-square-root bounds for the minimum count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix unit gain, rates one and six, and command spacing log(5/4). "
                        + "For z in [51/25,41/20], set f_n(z) = z^n/4 - z^(-n). "
                        + "The attainable set is the convex hull of zero and the two vertices "
                        + "with coordinates f_n(z) and f_n(5z/4). Write M = (5/4)^6. "
                        + "In coordinates (x,y-Mx), let H(s,f) be the height at x=16 "
                        + "of the chord through the slow vertex at s and the fast vertex at f. "
                        + "The diagonal height H(z,z) attains its maximum q at an interior point zStar.")),
                    Paragraph(Text(
                        "For clearance epsilon, the observation has coordinates (16,16M+q+epsilon) "
                        + "before the shear. Each closed certificate interval lies in the window "
                        + "and has one linear functional strictly smaller on all its attainable sets "
                        + "than at the observation. A cover may have overlapping intervals. "
                        + "For all sufficiently small positive epsilon a least cover count N exists, "
                        + "and positive constants c and C bound it between c/sqrt(epsilon) "
                        + "and C/sqrt(epsilon).")),
                    Paragraph(Text(
                        "Rational derivative bounds give quadratic contact at the maximum. "
                        + "The deficit q-H(t,t) is bounded below by the squared distance to zStar "
                        + "and above by a constant times that squared distance. The derivative "
                        + "of the fast argument of H is strictly positive near (zStar,zStar). "
                        + "In a right-hand interval of width proportional to sqrt(epsilon), "
                        + "placing equally spaced points forces a pair a < b in one certificate "
                        + "if the count is too small. The mixed chord H(a,b) then lies above the observation, "
                        + "which lies above the fast ray. The resulting mixed triangle contains the observation. "
                        + "A functional that strictly separates from each of its three vertices cannot do so.")),
                    Paragraph(Text(
                        "A uniform bound on the fast-argument derivative controls the height of all mixed "
                        + "chords on short intervals. The admissible interval length is proportional "
                        + "to epsilon plus the squared distance to zStar. An equal-step partition in "
                        + "arctan((t-zStar)/sqrt(epsilon))/sqrt(epsilon) satisfies that length condition. "
                        + "The range of the new coordinate has length at most pi/sqrt(epsilon). "
                        + "When all mixed chords lie below the observation, the slow and fast vertices "
                        + "give a nonempty interval of separating slopes. A negative slope in that interval "
                        + "also separates from the zero vertex. This constructs the upper-bound cover.")),
                    Paragraph(Text(
                        "In offset time z = exp(T+u), T is the midpoint of the logarithms "
                        + "of the window endpoints. The zero vertex represents a dormant cell "
                        + "available to hold remaining mass. Applying the bounds to a prescribed prime window "
                        + "requires the two response curves and that dormant cell in the same system. "
                        + "The bounds give the order of the count, with constants depending on this model."))),
                DescribeRole.Theorem))));
}
