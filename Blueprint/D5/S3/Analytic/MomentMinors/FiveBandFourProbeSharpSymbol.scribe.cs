using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class FiveBandFourProbeSharpSymbolDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four-probe positivity determines the sharp symbol floor for a normalized five-band kernel.",
        H("The sharp five-band symbol floor at four probes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-four-probe-symbol-floor"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/MomentMinors/FiveBandFourProbeSharpSymbol.sharp_four_probe_symbol_floor"),
                H("An attained lower bound for the full symbol"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a complex square-integrable generator of positive squared norm, zero "
                        + "almost everywhere outside [b, b+w], with w < L and L > 0. Use the "
                        + "normalized autocorrelation with band period L and complex integer-indexed "
                        + "coefficients a_j. Set a₀ = 1 and a_j = 0 for |j| > 2, with a_{−j} "
                        + "the complex conjugate of a_j. Require the Gram matrix to be positive "
                        + "semidefinite at every real four-probe tuple.")),
                    Paragraph(Text(
                        "Set r = (√5−1)/2 and m = (√(5+4r)−1)/2. For each complex unit phase z, "
                        + "the full symbol 1 + 2 Re(a₁z + a₂z²) is at least 1 − 2m. "
                        + "For the same generator and period, this value is attained at z = 1 "
                        + "by a₁ = −(m−r) and a₂ = −r.")),
                    Paragraph(Text(
                        "Write x = Re(a₁z) and y = Re(a₂z²). The palindromic probe weights "
                        + "(p, 1, 1, p) at consecutive sites give "
                        + "0 ≤ p² + 1 + (2p+1)x + 2py. At the doubled sites the section has "
                        + "only the single side band, so the same weights with p = r give y ≥ −r. "
                        + "Use p = −(x+y) in the consecutive inequality to obtain "
                        + "p² + p ≤ 1 + r = m² + m, hence p ≤ m.")),
                    Paragraph(Text(
                        "For attainment, the bounded lattice reduction has 27 gap patterns "
                        + "with each of three gaps in {1,2,3}. At the proposed real coefficients, "
                        + "each matrix is I−A with A symmetric and entrywise nonnegative. "
                        + "A positive vector w with Aw ≤ w proves positivity by applying "
                        + "the inequality 2ab ≤ a²+b² after scaling by w.")),
                    Paragraph(Text(
                        "The consecutive and doubled sections use weights (m,1,1,m) and "
                        + "(r,1,1,r), respectively. The other patterns use integer weights for "
                        + "the entrywise upper bounds m−r ≤ 1/4 and r ≤ 5/8. This certifies the "
                        + "same attaining pair in every lattice pattern.")),
                    Paragraph(Text(
                        "The hypotheses concern order-four positivity. A stationary determinantal "
                        + "point process also requires the full spectral occupation to lie in "
                        + "[0,1] almost everywhere and the local trace-class condition."))),
                DescribeRole.Theorem))));
}
