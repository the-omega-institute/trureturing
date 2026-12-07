using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class FirstPrimeSweptLowerBoundaryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/FirstPrimeSweptLowerBoundary.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fastest final ray attains the lower boundary of the swept first-prime hull on its full horizontal projection.",
        H("Sharp lower boundary of the first-prime sweep"),
        Blocks(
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
