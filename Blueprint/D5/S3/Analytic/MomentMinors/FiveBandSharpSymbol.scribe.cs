using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class FiveBandSharpSymbolDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three-probe positivity determines the sharp symbol floor for a normalized five-band kernel.",
        H("The sharp five-band symbol floor at three probes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-symbol-floor"),
                DeclarationHandle.Create("D5/S3/Analytic/MomentMinors/FiveBandSharpSymbol.sharp_symbol_floor"),
                H("An attained lower bound for the full symbol"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a complex square-integrable generator of positive squared norm, "
                        + "zero almost everywhere outside [b, b+w], with w < L and L > 0. "
                        + "Use its normalized autocorrelation at period L. The coefficients a_j "
                        + "are complex and indexed by integers, with a₀ = 1, a_j = 0 for |j| > 2, "
                        + "and a_{−j} the conjugate of a_j. Assume that the Gram matrix is positive "
                        + "semidefinite at every real three-probe tuple.")),
                    Paragraph(Text(
                        "Write r = 1/√2 and s = √((1−r)/2). For every complex unit phase z, "
                        + "the real symbol 1 + 2 Re(a₁z + a₂z²) is at least 1 − 2(r+s). "
                        + "The bound is reached for the same generator and period at z = 1, "
                        + "with a₁ = −s and a₂ = −r.")),
                    Paragraph(Text(
                        "Absorb the unit phase into x = a₁z and y = a₂z². The consecutive-gap "
                        + "constraint gives |y−x²| ≤ 1−|x|². Taking real parts and using "
                        + "Re(x²) + |x|² = 2 Re(x)² yields Re(y) ≥ 2 Re(x)²−1. "
                        + "The doubled-gap constraint gives Re(y) ≥ −r.")),
                    Paragraph(Text(
                        "If Re(x) ≥ −s, the two separate lower limits give the desired sum. "
                        + "For Re(x) < −s, put p = −Re(x). Since s ≥ 1/4, the excess of "
                        + "2p²−1 over −r equals 2(p−s)(p+s) and covers the shortfall p−s. "
                        + "The attaining real coefficients satisfy the consecutive and doubled "
                        + "constraints with equality, and s²+r² ≤ 1 gives the mixed-gap constraint.")),
                    Paragraph(Text(
                        "This extremum uses positivity at order three. A determinantal point "
                        + "process still requires the full spectral occupation to lie between "
                        + "zero and one almost everywhere and the local trace-class condition."))),
                DescribeRole.Theorem))));
}
