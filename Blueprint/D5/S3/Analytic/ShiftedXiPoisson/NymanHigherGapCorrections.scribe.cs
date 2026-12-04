using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanHigherGapCorrectionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact higher finite-gap corrections at positive depth",
        H("Higher finite-gap corrections at moving depth"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("higher-gap-recurrence"),
                DeclarationHandle.Create(Prefix + "higher_gap_recurrence"),
                H("Integer and half-integer gap moments give all successive corrections"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a positive depth parameter a, a nonnegative integer exponent m, "
                        + "and a finite nonempty real gap vector p. Let Y = Σᵢpᵢ²Xᵢ for independent "
                        + "unit-rate exponentials Xᵢ, and set hₖ = E[Yᵏ]/k!. The scaled signed "
                        + "exponential Taylor remainder averaged over Y is Hₖ(u). It satisfies "
                        + "0 ≤ Hₖ ≤ hₖ and u²(hₖ − Hₖ) = Hₖ₊₁ at positive u.")),
                    Paragraph(Text(
                        "For k > 0, Taylor's integral remainder expresses hₖ − Hₖ as the expectation "
                        + "of the integral from 0 to Y of the Laplace deficit weighted "
                        + "by (Y − t)^(k−1)/(k−1)!. The half-line "
                        + "deficit integral is √(πt), and the beta integral gives the multiplier "
                        + "2/Γ(k+3/2) after scaling. At k = 0 the half-line deficit gives the "
                        + "same formula directly.")),
                    Paragraph(Text(
                        "Writing L for the number of gaps, let Aₖ be the half-line mass of "
                        + "Hₖ(u) times the mixed-rate remainder R_(L+k)(a,u²). Then A₀ is the "
                        + "original weighted resolvent integral. For every k, Aₖ equals "
                        + "hₖJ_(L+k)(a) minus the half-integer moment term times C_(L+k)(a), "
                        + "plus Aₖ₊₁. The latter lies between zero and hₖ₊₁J_(L+k+1)(a). "
                        + "The formulas allow zero and repeated squared gaps."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quartic-quintic-correction"),
                DeclarationHandle.Create(Prefix + "quartic_quintic_correction"),
                H("The quartic and quintic terms leave a signed sixth-order remainder"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let S = Σᵢpᵢ². The residual E after the cubic term is A₂. Its order-four "
                        + "term is (S² + Σᵢpᵢ⁴)J_(L+2)(a)/2. Independent distinct exponential "
                        + "coordinates have mixed moment one, while a single coordinate has "
                        + "second moment two.")),
                    Paragraph(Text(
                        "The order-five term is −16C_(L+2)(a) E[Y^(5/2)]/(15√π). Subtracting "
                        + "both terms from E gives A₃, bounded between zero and h₃J_(L+3)(a). "
                        + "Applying these integral formulas to a root requires the pole balance "
                        + "at the same depth and a comparison with the corresponding truncated root."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-fourth-remainder"),
                DeclarationHandle.Create(Prefix + "pairFourthResidual_tendsto"),
                H("The fourth-order remainder along ordered two-gap paths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix m and let the depth a tend to a₀ > 0 along any filter. Suppose q tends to zero and eventually 0 ≤ p < q. For two gaps, put h₂ = p⁴+p²q²+q⁴. Then A₂/h₂ tends to J₄(a₀)."
                    + " " + "The nonnegative deficit h₂−H₂ has half-line mass K₂ = 2(q⁷−p⁷)/(q²−p²), with factor 4/π in the integral. The two-point divided difference gives 2q ≤ K₂/h₂ ≤ 7q/3."
                    + " " + "Since 0 ≤ R₄(a,u²) ≤ C₄(a), the difference J₄(a)−A₂/h₂ lies between zero and (7q/3) C₄(a). The depth comparison bounds C₄(a) and makes J₄ continuous near a₀."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexGapMass")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/HypergeometricShiftTuran/Defs"))
        ]));
}
