using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanFiniteGapSeriesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapSeries";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Convergence of the finite-gap series",
        H("Convergence of the finite-gap series"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-gap-series-convergence"),
                DeclarationHandle.Create(Module + ".finite_gap_series_convergence"),
                H("The largest inverse pole scale and the largest squared gap give the convergence boundary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a positive depth parameter a, an integer m ≥ 0, and a nonempty finite "
                        + "real gap vector p. Let v be the largest squared gap and b the largest inverse "
                        + "scale among the two unit poles and the m poles at scale a. Thus b = 1 "
                        + "when m = 0, and b = max(1, 1/a) otherwise.")),
                    Paragraph(Text(
                        "The coefficient sequence lists hₖJ_(L+k) in degree 2k and −C_(L+k)Kₖ "
                        + "in degree 2k + 1. When bv < 1, choose b < d < t with tv < 1. The positive "
                        + "resolvent coefficients have a geometric bound at scale d, and the "
                        + "exponential moment at t bounds the normalized integer moments by a "
                        + "constant times t^(−k). Integrating the Cauchy profile bounds Jⱼ by "
                        + "2(Cⱼ + Cⱼ₋₁) and Kₖ by 2(hₖ + hₖ₊₁). Both kinds of coefficients "
                        + "have a common summable geometric majorant. There exist C ≥ 0 and "
                        + "0 ≤ ρ < 1 such that 0 ≤ Aₖ₊₁ ≤ Cρ^(k+1) for every k. Telescoping "
                        + "the recurrence and letting the remainder tend to zero gives the "
                        + "original finite-gap integral.")),
                    Paragraph(Text(
                        "At bv ≥ 1, a maximizing pole supplies a lower bound proportional to bᵏ. "
                        + "A single maximizing gap coordinate supplies the lower bound "
                        + "Kₖ ≥ 2v^(k+1/2) from its unit-exponential moment. There is a c > 0 "
                        + "such that the coefficient in degree 2k+1 is at most −c for every k, "
                        + "including at bv = 1. The criterion "
                        + "applies to the individual coefficients with repeated or zero gaps."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections"))
        ]));
}
