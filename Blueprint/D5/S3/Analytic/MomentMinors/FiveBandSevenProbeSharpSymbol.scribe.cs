using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class FiveBandSevenProbeSharpSymbolDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp five-band symbol floor is attained under seven-probe positivity.",
        H("The sharp five-band symbol floor at seven probes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-seven-probe-symbol-floor"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/MomentMinors/FiveBandSevenProbeSharpSymbol.sharp_seven_probe_symbol_floor"),
                H("An attained lower bound for the full symbol"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a complex square-integrable generator of positive squared norm, zero "
                        + "almost everywhere outside [b, b+w], with w < L. The support and positive norm imply L > 0. Form the kernel "
                        + "from translates of the normalized autocorrelation spaced by L. The "
                        + "central coefficient is 1, the coefficients beyond the first two "
                        + "sideband pairs are zero, and negative indices carry the conjugate "
                        + "coefficients. Feasible coefficients give positive semidefinite Gram "
                        + "matrices at every real seven-probe tuple, including repeated positions.")),
                    Paragraph(Text(
                        "Put r = 1/(2 cos(π/8)). It lies between 5411/10000 and 5412/10000 "
                        + "and solves 2r⁴−4r²+1 = 0. The first-band extremizer x lies between "
                        + "93/1000 and 47/500 and solves "
                        + "(1−r−r²)(1−2r²)−(4+5r+4r²)x²+2x⁴ = 0. It is the largest "
                        + "real x making the consecutive section positive semidefinite. "
                        + "For every unit complex phase z, the symbol 1+2 Re(a₁z+a₂z²) "
                        + "is at least 1−2(x+r). The same generator and period realize "
                        + "equality at z = 1 with a₁ = −x and a₂ = −r.")),
                    Paragraph(Text(
                        "The consecutive section saturates on a positive vector "
                        + "(p,q,s,1,s,q,p). Its two lag weights are 2pq+2qs+2s and "
                        + "2ps+2q+s². Rational bounds on the vector show that the first weight "
                        + "is at least the second. The doubled section gives Re(a₂z²) ≥ −r. "
                        + "Adding the two inequalities with the resulting nonnegative weights "
                        + "gives the full-phase bound.")),
                    Paragraph(Text(
                        "Gap compression leaves 21 sections. The consecutive and doubled "
                        + "sections are certified by positive vectors with saturated row "
                        + "inequalities. Each of the 19 mixed sections admits positive integer "
                        + "row weights at x = 47/500 and r = 271/500. Entrywise monotonicity "
                        + "preserves the certificate at the attaining pair, including all "
                        + "arbitrary real seven-probe tuples through the gap reduction.")),
                    Paragraph(Text(
                        "The bound concerns seven-probe positivity. A stationary determinantal "
                        + "point process also requires the full spectral occupation in [0,1] "
                        + "almost everywhere and the local trace-class condition."))),
                DescribeRole.Theorem))));
}
