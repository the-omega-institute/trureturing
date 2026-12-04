using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class FirstPrimeChordMonotonicityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/FirstPrimeChordMonotonicity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The active first-prime chord descends with offset. The initial triangle gives the swept upper boundary on the initial bracket. The fastest final ray gives the lower boundary on the entire projection.",
        H("Chord height and swept hull boundaries in the active first-prime window"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("derivative-neg"),
                DeclarationHandle.Create(Prefix + "derivative_neg"),
                H("The chord descends as the common offset increases"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take rates 0<a<b, command spacing d>0, and clock time t>0. Both paired responses "
                        + "are active and their effective times lie strictly within the first-prime window "
                        + "when log(2)<a*t and b*(t+d)<log(3). For rate s the two response coordinates "
                        + "are sinh(s*t-log(2)) and sinh(s*(t+d)-log(2)). The slope comparison uses one common gain unit. "
                        + "At a fixed abscissa x strictly between the two first-response coordinates, "
                        + "the derivative of the slow-fast chord height with respect to t is negative.")),
                    Paragraph(Text(
                        "Apply Cauchy's mean-value theorem along the rate variable between a and b. "
                        + "At the intermediate rate the first hyperbolic cosine is at most the second, "
                        + "since both arguments are nonnegative and the second is larger. The chord slope "
                        + "is therefore at least (t+d)/t.")),
                    Paragraph(Text(
                        "Along a single rate curve the offset tangent has slope equal to the second "
                        + "hyperbolic cosine divided by the first. The derivative of the hyperbolic cosine "
                        + "is bounded above by sinh(log(3)-log(2))=5/12 on the relevant interval. "
                        + "Since s*t<log(3)<12/5 and the first hyperbolic cosine is at least one, "
                        + "the tangent slope is strictly below (t+d)/t. This holds for both vertices.")),
                    Paragraph(Text(
                        "Differentiation of the interpolation expresses the chord-height derivative "
                        + "as the positive barycentric average of the two vertical velocities after "
                        + "subtracting the chord slope times each horizontal velocity. Both adjusted "
                        + "velocities are negative. Thus the chord has no stationary height while the "
                        + "two effective-time constraints and the abscissa bracket hold. "
                        + "The conclusion concerns the chord joining these two active vertices. "
                        + "Activation crossings, other hull faces and additional prime terms require "
                        + "separate analysis."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("swept-upper-boundary"),
                DeclarationHandle.Create(Prefix + "upper_boundary"),
                H("The initial triangle attains the swept upper boundary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take extreme rates a<b contained in a set of rates all between a and b. "
                        + "The command spacing d is positive. Let the closed interval run from t₀ to t₁, "
                        + "with 0<t₀≤t₁, log(2)<a*t₀, and b*(t₁+d)<log(3). The lower time bound forces a>0. "
                        + "Let A and B be the responses at rates a and b at t₀, and include the dormant zero "
                        + "in the convex hull K of all paired responses swept over the interval.")),
                    Paragraph(Text(
                        "Let c be the slope of the chord from A to B and r the slope of the ray from zero to B. "
                        + "The affine line of slope min(c,r) through B lies above zero and every point of K. "
                        + "On the closed bracket from the first coordinate of A to that of B, its ordinate "
                        + "is the maximum of the chord ordinate and the ray ordinate. A point on the appropriate "
                        + "segment of the initial triangle attains the bound at each abscissa.")),
                    Paragraph(Text(
                        "At t₀ the ratio of the two rate derivatives increases with rate. "
                        + "The hyperbolic addition formula writes its variable factor as cosh(s*d) "
                        + "plus sinh(s*d) times sinh(s*t₀-log(2))/cosh(s*t₀-log(2)). "
                        + "Cauchy's mean-value theorem applies to the adjacent rate intervals, so every rate "
                        + "between a and b lies below the extreme chord at the initial time.")),
                    Paragraph(Text(
                        "Both initial slopes are at least (t₀+d)/t₀. For the ray, start the rate secant "
                        + "at the first-coordinate activation where that coordinate is zero "
                        + "and the second coordinate is nonnegative. Throughout the offset interval "
                        + "each time tangent has slope strictly below (t+d)/t, which decreases with t. "
                        + "The signed height "
                        + "above the fixed support therefore decreases along every rate curve, "
                        + "and the resulting half-plane contains its entire swept convex hull.")),
                    Paragraph(Text(
                        "The upper boundary result uses the two effective-time inequalities throughout "
                        + "the window and the dormant zero. The upper boundary outside the initial bracket "
                        + "requires a separate estimate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("swept-lower-boundary"),
                DeclarationHandle.Create(Prefix + "lower_boundary"),
                H("The fastest final ray attains the swept lower boundary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The rates lie between a and b and include b. Fix positive spacing d and a "
                        + "closed time interval with 0<t₀≤t₁, log(2)<a*t₀ and b*(t₁+d)≤log(3). "
                        + "Let F be the response at rate b and time t₁. Its first coordinate is positive. "
                        + "The swept convex hull with the dormant zero projects to the interval "
                        + "from 0 to the first coordinate of F. The ray through F bounds it below, "
                        + "and the segment from zero to F attains that bound at every abscissa.")),
                    Paragraph(Text(
                        "For each active vertex write u=s*t-log(2) and v=s*(t+d)-log(2). "
                        + "At a fixed rate, the antitonicity of sinh(u+s*d)/sinh(u) in positive u "
                        + "allows comparison with t₁. At t₁ the rate derivative has numerator "
                        + "d*cosh(v)*sinh(u)-t₁*sinh(s*d) and positive denominator sinh(u) squared. "
                        + "The first-prime cap bounds cosh(v)*sinh(u) by 65/144, "
                        + "which is less than log(2) and hence less than s*t. As sinh(s*d) "
                        + "is at least s*d, the rate numerator is negative.")),
                    Paragraph(Text(
                        "The smallest active-vertex ratio is therefore attained at F. Each vertex also has "
                        + "first coordinate at most the first coordinate of F. These linear "
                        + "inequalities extend to the convex hull. Interpolating between zero and F "
                        + "gives the attaining segment. The result allows a single active rate or "
                        + "a singleton sweep interval t₀=t₁. Equality at the upper cap applies "
                        + "to the normalized paired sinh formula. Activation crossings and "
                        + "subsequent prime terms require separate control."))),
                DescribeRole.Theorem))));
}
