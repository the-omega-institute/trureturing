using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Pick;

internal sealed class ThreeHeightBackgroundBudgetDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Pick/ThreeHeightBackgroundBudget.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The complete positive-measure response of the three-height cancelling direction has a unique peak and an attained sharp mass threshold.",
        H("The sharp complete-measure background budget"),
        Blocks(
            Paragraph(Text(
                "For three positive real heights a,b,c, put D=(a squared minus one)(b squared minus one)(c squared minus one) and C=a squared times b squared times c squared, and assume D is positive. " +
                "Define P(x)=(x+a squared)(x+b squared)(x+c squared) and phi(x)=x(x+1)/P(x). " +
                "A finite positive weighted measure eta on the full real axis has response equal to the integral of phi(t squared) against eta. " +
                "The measure is allowed to have unbounded support and need not be symmetric. Zero measure is included.")),
            Describe.Lean(
                DescribeId.Create("three-height-sharp-complete-background-budget"),
                DeclarationHandle.Create(Module + "sharp_complete_background_budget"),
                H("Unique peak, complete integral bound, and the exact strict budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "There is a unique positive s satisfying C=s squared+D(s/(s+1)) squared: every positive u satisfying that equation equals s. The value phi(s) is positive. " +
                        "For every x at least zero, phi(x) is at most phi(s), with equality if and only if x=s. This characterizes a unique peak, including the endpoint x=0. " +
                        "For every finite positive measure eta, phi(t squared) is integrable and its integral is at most the total mass of eta times phi(s). " +
                        "For every real B at least zero, the two atoms at plus and minus sqrt(s), each of weighted mass B/2, have total mass B and response exactly B phi(s). " +
                        "Consequently every finite positive measure of mass at most B has response strictly below 2/D if and only if B is strictly below 2/(D phi(s)). Equality of the budgets is excluded by the attaining atoms.")),
                    Paragraph(Text(
                        "Existence follows by the intermediate value theorem applied to h(u)=u squared+D(u/(u+1)) squared on a finite nonnegative interval. " +
                        "The pointwise estimate follows from the exact stationary gap: phi(s)-phi(x) equals (x-s) squared times (C+s squared x)(s+1), divided by s P(x)P(s). " +
                        "All factors other than the square are strictly positive. This gives both the maximum and its equality condition without a second derivative. " +
                        "Continuity and this bound establish integrability before integral monotonicity is applied; no undefined integral is used as a finite response."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "In the particular domain a,b,c greater than one, for the scalar mirror transfer f(z)=1/(i-z)+1/(-i-z), the existing affine three-height calculation uses v=(a(b-c),b(c-a),c(a-b)) and Delta=(a-b)(b-c)(c-a). " +
                "Its pole-pair quadratic value is minus 2 Delta squared divided by D. Direct rational algebra gives the real-pole squared response Delta squared times t squared divided by P(t squared). " +
                "Thus the normalized measure functional treated here is the required complete weighted response for that direction. For a Herglotz representation, eta is the measure dnu(t)/(1+t squared); a nonnegative affine drift adds to the anchor budget and cancels on v. " +
                "The weighted attaining atoms have mass B/2 each; the original unweighted Herglotz atoms have mass B(s+1)/2 each. Scalar equality allows any distribution of weighted mass between the two support points. " +
                "Pairwise distinctness is needed when this normalized bound is multiplied by Delta squared to certify a strictly negative vector. It is unnecessary for the scalar maximum proved here.")),
            Paragraph(Text(
                "The compiled theorem is the complete scalar measure optimum. The real-pole rational identity and the sum-integral identification with the original full complex Gram are written mathematical correspondences here, not additional compiled conclusions. " +
                "No uniqueness of balanced masses, positivity classification of the full completed Gram, Hermite-Biehler realization, or same-data Petersson transfer follows from the scalar optimum alone. " +
                "This result assumes no RH statement and supplies no arithmetic operator or normalization certificate. Definite theta-lift Gram positivity still needs its own transfer identity, actual adjoint, original metric, and complete error and tail bounds.")))));
}
