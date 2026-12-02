using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Midline.Cayley;

internal sealed class StationaryJetKernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Midline/Cayley/StationaryJetKernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The stationary numerator determines an exact local fiber modulo a root-power ideal without a regular-node assumption.",
        H("The exact stationary-jet fiber"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exact-stationary-jet-ideal"),
                DeclarationHandle.Create(Module + "stationary_ideal_iff"),
                H("All stationary jets and all zero orders"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let K be a field of characteristic zero, let P be a nonzero polynomial over K, let H be any polynomial, and let ell be a natural number. Write m for the multiplicity of zero as a root of P, and set s=(ell+1)-m using natural subtraction. Then X to the power ell divides H'P-HP' if and only if there is a scalar c in K such that X to the power s divides H-cP. The exponent is max(ell+1-m,0); subtracting before adding one would give a different statement when m exceeds ell. There is no nonvanishing assumption on P at zero.")),
                    Paragraph(Text(
                        "Choose c to be the coefficient of H at degree m divided by the nonzero coefficient of P at that degree. The difference D=H-cP has zero coefficient at degree m. If D is nonzero, its order d differs from m. Factor D=X to the power d times A and P=X to the power m times B, where both A and B have nonzero constant coefficient. Multiplying the stationary numerator by X gives X to the power d+m times ((d-m)AB+X(A'B-AB')). Characteristic zero makes d-m nonzero in K. The final factor therefore has nonzero constant coefficient, and the stationary numerator has order exactly d+m-1. Its divisibility by X to the power ell is precisely the required inequality s<=d. The zero difference is immediate.")),
                    Paragraph(Text(
                        "Conversely, subtracting any constant multiple of P leaves H'P-HP' unchanged. If X to the power s divides this difference and X to the power m divides P, differentiation reduces each available root power by at most one. Since ell+1<=s+m, each of the two products in the stationary numerator is divisible by X to the power ell. This also covers s=0, m=0 and ell=0 without assigning an order to the zero polynomial.")),
                    Paragraph(Text(
                        "The field and characteristic assumptions have distinct roles. Over the integers, P=2 and H=1 at ell=0 would require a scalar c with 1=2c. In positive characteristic p, P=1 and H=X to the power p have zero stationary numerator, but no scalar c makes H-c divisible by X to the power p+1. The nonzero denominator hypothesis is also needed: for P=0 and H=1 the left side always holds while the right side fails."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "At a regular node, m=0 and the criterion reads H=cP modulo X to the power ell+1. For two nonvanishing denominator polynomials P and Q, put H=Q-P. The difference of their logarithmic derivatives is (H'P-HP')/(PQ); the denominator is a local unit. Thus the criterion describes the complete ambiguity in consecutive ordinary resolvent-trace jets. At a singular node it is an algebraic statement about the stationary numerator; the ordinary resolvent is undefined there. Translation replaces zero by an arbitrary node and X by the corresponding linear factor.")),
            Paragraph(Text(
                "The criterion is compatible with the metric conversion in the finite theta Gram dictionary. If the target metric changes by a positive factor and the determinant polynomials transform as Pnew(u)=rho to the power minus n times Pold(rho u), use the same transformation for H. Every coefficient at degree j gains the factor rho to the power j-n. Root orders and root-power divisibility are preserved, so the exact stationary fiber is transported at corresponding nodes. Actual ordinary resolvent jets retain their numerical scale factors. The result supplies a finite polynomial reconstruction relation; it identifies no arithmetic zeta divisor, no limiting spectral operator, and no independent proof of RH.")))));
}
