using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilLimitingSecantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Explicit lower secants for Dencil's limiting correlation.",
        H("Explicit lower secants for Dencil's limiting correlation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-limiting-correlation-integral-secant-explicit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilLimitingSecant.limitingCorrelationIntegral_secant_explicit"),
                H("Lower secants at the left endpoint"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Let C∞(t,x) denote the limiting correlation in equation (20.4) of arXiv:2612.04540v1. "
                    + "For 0 < t < 1 and −1 < x < 1, the secant "
                    + "(C∞(t,x) − C∞(t,−1))/(x+1) is at least (19/240)(1−t). "
                    + "In particular, it is at least (8/125)(1−t) when x+1 ≥ 1/4. "
                    + "In the source angle u, x = −cos u and x+1 = 1−cos u."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dencil-limiting-correlation-integral-secant-moments"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilLimitingSecant.limitingCorrelationIntegral_secant_moments"),
                H("Secant bound from the density moments"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For 0 < t < 1 and −1 < x < 1 the secant is at least "
                    + "(1−t)[M₀+(3(x+1)/4)(M₀−M₂)], where M₀ = 118129/2025000 "
                    + "and M₂ = 8761331/318937500."))), DescribeRole.Theorem),
            Paragraph(Text(
                "Write ξ = x+1, v = (1−s)/(1+s), q = 2v/(1−v), and "
                + "W = [1−(1−s)^(1+t)]/s. The positive Jacobian is 2/(1+s)². "
                + "The left-end kernel derivative times (1−s) transforms to v²(1−v) with "
                + "the interval reversed, and the second kernel factor becomes 1+(3ξ/4)(1−v²). "
                + "The sine factor sin(πt)/(πt) is at least 1−t.")),
            Paragraph(Text(
                "Convexity of the exponential gives W ≥ 1+t(1−s) and therefore "
                + "W/(1+t) ≥ (1+v)/2. For v ≤ 1/3, the ratio q^t/(1+t) is at least q/2. "
                + "For v ≥ 1/3, the inequalities log q ≥ 2(q−1)/(q+1) and "
                + "q^t ≥ 1+t log q give the lower bound min(1, (7v−1)/(2(1+v))).")),
            Paragraph(Text(
                "Before the second kernel factor, the resulting lower density p(v) has pieces "
                + "(v³+v⁴)/2, v²(1−v)(7v−1)/4, and v²(1−v²)/2, "
                + "with breakpoints 1/3 and 3/5. Their polynomial integrals give "
                + "M₀ = ∫p = 118129/2025000 and M₂ = ∫v²p = 8761331/318937500 on [0,1]. "
                + "The secant is bounded below by (1−t)[M₀+(3ξ/4)(M₀−M₂)].")),
            Paragraph(Text(
                "For the uniform bound, use W ≥ 1+tv and keep the common factor 2^t/(1+t)². "
                + "The density underneath that factor is P(v) = v^(2+t)(1−v)^(1−t)(1+tv). "
                + "Pair P(v) with P(1−v), apply exp(y) ≥ 1+y to the two reciprocal powers, "
                + "and use (2v−1) log(v/(1−v)) ≥ 2(2v−1)². The paired polynomial "
                + "integrates to (1+t+2t²/5)/6, so ∫P ≥ (1+t+2t²/5)/12. "
                + "The bound log 2 ≥ 2/3 gives 2^t ≥ 1+2t/3+2t²/9. Multiplying these "
                + "bounds and dividing by (1+t)² yields 19/240 before the sine factor.")))));
}
