using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanFiniteScaleTailDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteScaleTail";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fourth gap at finite inverse-cutoff scale",
        H("A fourth gap at finite inverse-cutoff scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-gap-finite-scale-tail-critical-limit"),
                DeclarationHandle.Create(Module + ".threeGapSplitting_finiteScaleTail_critical_limit"),
                H("Critical mass with four gaps on the inverse-cutoff scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix natural depth and tail sizes m and N and a positive depth parameter a. "
                        + "Let b be the largest of the two unit depth rates and the m copies of a⁻¹, "
                        + "with multiplicity d+1, and set v=1/b. At positive cutoff k take squared gap rates "
                        + "v exp(α/k), v exp(β/k), v exp(γ/k), and v r_k, followed by N fixed squared rates "
                        + "strictly less than v. The three splitting exponents are arbitrary fixed real numbers. "
                        + "Assume 0 ≤ r_k ≤ 1 and k(1−r_k) → λ with λ ≥ 0.")),
                    Paragraph(Text(
                        "The integrated remainder mass at gap index N+3, divided by k^(d+3), tends to "
                        + "b C_tie/3 times the uniform probability average of "
                        + "exp(x₁α+x₂β+x₃γ−x₄λ) on the simplex x_i ≥ 0, Σ x_i=1. "
                        + "C_tie is the fixed triple-tie constant for the original N+3 gaps. "
                        + "In the first three barycentric coordinates the coordinate volume is 1/6, "
                        + "so the probability average is six times the coordinate integral. "
                        + "The factor 1/3 is the ratio 2!/3!, and the new depth power contributes b.")),
                    Paragraph(Text(
                        "The fourth normalized rate differs from exp(−λ/k) by o(1/k). "
                        + "Since both rates belong to [0,1], their j-th powers differ by at most "
                        + "k times the absolute rate difference whenever j ≤ k. "
                        + "This estimate bounds the error before summation against the positive triple remainder. "
                        + "The fixed four-exponential lattice sum is a Riemann sum over the coordinate simplex.")),
                    Paragraph(Text(
                        "For every nonnegative spectral argument s and each fixed order shift, "
                        + "the cubic-normalized remainder for the four normalized rates has the simplex integral divided by 1+s "
                        + "as its limit. At order k, restoring the scale v of the squared rates "
                        + "introduces a factor v^k in the remainder. After dividing out v^k as well as "
                        + "the cubic factor, the spectral factor for the original rates is 1/(1+v*s). "
                        + "The three-rate remainder is bounded by a constant times (k+1)^2 "
                        + "on orders at most k, so its spectral and shift corrections vanish on the cubic scale. "
                        + "Each strictly subcritical fixed rate adds its summable geometric factor. "
                        + "The critical depth kernel then transfers the gap limit to the integrated mass.")),
                    Paragraph(Text(
                        "The closed rate interval permits early zero rates and rates equal to one at any index. "
                        + "The limit includes λ=0 and all coincidences among the four exponents."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanApproachingTail")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapSplitting")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapFixedTail")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Quantum/Measurement/ConditionalSubentropyGuessingBound"))
        ]));
}
