using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace;

internal sealed class ActualPoissonClockPeriodsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonClockPeriods";
    private const string Classification = "D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers.classify";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At every positive width, the frozen classical Riemann hypothesis supplies the critical-line input for the actual Poisson trace. Its only period is zero and its normalized visibility lies strictly between minus one and one at every nonzero lag.",
        H("Periods and visibility of the actual Poisson trace"),
        Blocks(
            Theorem("common-prime-power-scale", "two_three_scale", "Scaling two and three",
                "If l is a natural number and 2l and 3l are prime powers, then l is at most one. "
                + "A prime divisor of l would have to be both two and three."),
            Theorem("no-positive-period", "no_positive_period", "Prime-power corners exclude a positive period",
                "Suppose a real function is differentiable at a positive time exactly when that time "
                + "is outside the logarithms of natural prime powers. Every positive period T would "
                + "translate the corners at log 2 and log 3 to two positive corners. The resulting "
                + "prime powers are 2 exp(T) and 3 exp(T). Their difference is the integer exp(T), "
                + "which exceeds one and contradicts the common scale bound."),
            Describe.Lean(DescribeId.Create("cosine-mixture"),
                DeclarationHandle.Create(Module + ".trace"),
                H("Cosine mixture"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For an arbitrary index type, the trace at s is the sum of the weights w(i) "
                    + "times cos(gamma(i) s), with real weights and frequencies."))),
                DescribeRole.Definition),
            Theorem("strict-mixture-bound", "abs_trace_lt_mass", "Strict mass bound for a cosine mixture",
                "For summable, strictly positive weights and a mixture with no positive period, "
                + "the absolute trace at each nonzero lag s is strictly below the sum of the weights. "
                + "Equality at either sign forces all positively weighted cosines to have that sign. "
                + "The double-angle formula then makes 2s a nonzero period, and a negative period "
                + "gives a positive one."),
            Describe.Lean(DescribeId.Create("actual-trace-periods"),
                DeclarationHandle.Create(Module + ".actualTrace_periodic_iff"),
                H("The only period of the actual trace is zero"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive width eta and real T, T is a period of the full actual trace "
                    + "if and only if T is zero. The positive-time differentiability classification "
                    + "in ActualPoissonPrimePowers.classify uses the frozen critical-line theorem. It supplies the prime-power corners for the abstract period obstruction. A negative period would give a positive one. "),
                    Ref(Classification))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-poisson-weight"),
                DeclarationHandle.Create(Module + ".actualWeight"),
                H("Weights on the actual zero enumeration"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The weight at width eta for the natural-number index i is the reciprocal "
                    + "of eta squared plus the squared imaginary part of actualZero(i). The "
                    + "enumeration retains both signs and analytic multiplicities."))),
                DescribeRole.Definition),
            Theorem("normalized-spectral-identity", "actualTrace_normalized_eq_spectral",
                "The normalized trace is the full spectral average",
                "For all real widths eta and lags s, the trace at s divided by the trace at zero "
                + "equals the cosine sum with each weight divided by the total spectral weight. "
                + "This is an identity of Lean real expressions, with division defined at zero. "
                + "At positive width the normalizing mass is strictly positive and finite. At width one half, the frozen critical-line theorem identifies the arithmetic kernel K with the cosine sum over the imaginary parts of the actual zeros, all of whose real parts equal one half. At general positive width the arithmetic expression includes the width correction. At every real width and lag, actualTrace_normalized_eq_spectral follows directly from the cosine-sum definition of actualTrace and totalized division."),
            Theorem("strict-actual-visibility", "actualTrace_strict_visibility",
                "Strict visibility for the positive-width actual trace",
                "At positive width and any nonzero real lag, the absolute value of the normalized "
                + "actual trace is strictly below one. Each raw weight is positive and bounded by "
                + "max(1, 1/(4 eta^2)) times its half-width weight, which gives absolute summability. "
                + "The frozen riemannHypothesis theorem in D5.S3.Zeros.GRH supplies the RH input to "
                + "actual_cosine_hasSum at lag zero. The positive mass permits division in both strict bounds."))));

    private static DocumentBlock.Describe Theorem(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);
}
