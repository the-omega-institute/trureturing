using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation.ErrorExponents;

internal sealed class AttainedEnvelopeCrossingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Estimation/ErrorExponents/AttainedEnvelopeCrossing.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compact affine envelopes have a unique crossing under opposite supporting tangents; separate group rates and a multiplier dual imply a conditional Bayes exponent.",
        H("Attained envelopes and their crossing"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("attained-envelope-optimizer"),
                DeclarationHandle.Create(Module + "exists_optimizer"),
                H("An optimizer on the closed tilt interval"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real function F continuous on [0,1], define score(F,x,t) = "
                    + "1 − F(t) + tx and rate(F,x) as its supremum over t ∈ [0,1]. "
                    + "For every real x an actual tilt attains this supremum. Compactness "
                    + "also gives continuity in x. Assume F(0) = 1. The rate is nonnegative. "
                    + "If F(t) ≥ 1 + dt for t ∈ [0,1], the rate is zero for x ≤ d. "
                    + "If F has derivative d at zero and x > d, some positive tilt gives a "
                    + "positive score. Whenever the rate is positive, an attaining tilt is "
                    + "positive, so increasing x strictly increases the rate."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("attained-envelope-unique-crossing"),
                DeclarationHandle.Create(Module + "unique_crossing"),
                H("The unique interior crossing"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let C,Q be continuous on [0,1], with C(0) = C(1) = Q(0) = 1. "
                    + "TraceRegularity also requires D > 0, C′(0) = −D, Q′(0) = D, "
                    + "and the support inequalities C(t) ≥ 1 − Dt and Q(t) ≥ 1 + Dt "
                    + "throughout [0,1]. Put H(r) = rate(C,a₁ − r) and "
                    + "G(r) = rate(Q,r − a₀). For any real a₀ < a₁ there is exactly "
                    + "one r in (D + a₀,D + a₁) satisfying H(r) = G(r). "
                    + "The endpoint values have opposite signs for G − H, and the "
                    + "positive envelopes are strictly monotone in opposite directions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("attained-envelope-strict-upper"),
                DeclarationHandle.Create(Module + "H_strict_upper"),
                H("A strict upper bound at every interior point"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under TraceRegularity, r < D + a₁ implies H(r) < D + a₁ − r. "
                    + "At an attained tilt t < 1, the supporting-line estimate leaves "
                    + "the positive margin (1 − t)(D + a₁ − r). At t = 1, "
                    + "C(1) = 1 and D > 0 give strictness. Thus for any "
                    + "r ∈ (D + a₀,D + a₁), the exponent r + H(r) lies in the "
                    + "same open interval; positivity supplies its strict lower bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("attained-envelope-bayes-limit"),
                DeclarationHandle.Create(Module + "bayes_exponent_limit"),
                H("The conditional logarithmic Bayes limit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Assume TraceRegularity and an interior crossing r⋆. BayesInput "
                        + "supplies positive scales M(k) tending to infinity, positive "
                        + "β(k), nonnegative B(r,k), and separate exponential rates "
                        + "H(r),G(r) for A(r,k),B(r,k) at every interior r. ExpRate "
                        + "means the two exponential inequalities with every fixed "
                        + "positive slack, eventually in k.")),
                    Paragraph(Text(
                        "The input further requires A − B to be monotone in r, "
                        + "exp(−rM(k))A(r,k) to be antitone, and β(k) to be the "
                        + "least upper bound of exp(−rM(k))(A(r,k) − B(r,k)) over "
                        + "all real r. These conditions imply −log β(k)/M(k) → "
                        + "r⋆ + H(r⋆). Away from the crossing, unequal group rates "
                        + "make the faster term at most half the slower term. The dual "
                        + "and monotonicities give finite-threshold logarithmic bounds, "
                        + "then continuity squeezes their thresholds to r⋆. No rate "
                        + "for the cancelling difference at r⋆ is assumed."))),
                DescribeRole.Theorem))));
}
