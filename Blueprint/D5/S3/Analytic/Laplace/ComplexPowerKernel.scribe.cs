using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Laplace;

internal sealed class ComplexPowerKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Gamma formula for the complex Laplace power kernel extends to nonzero imaginary scales by Abel damping.",
        H("The Laplace power kernel and its Abel boundary"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("complex-laplace-power-integral"),
                DeclarationHandle.Create("D5/S3/Analytic/Laplace/ComplexPowerKernel.integral_cpow_mul_exp_neg_mul_complex_Ioi"),
                H("The power integral on the right half-plane"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Analysis/nist2026dlmfgammalaplace")),
                Blocks(
                    Paragraph(Text("Let the complex order a and the complex scale z both have positive real part. Integrate the principal complex power of x with exponent a minus one against the exponential with exponent minus z times x, over positive real x. The answer is Gamma of a times the principal power of z with exponent minus a.")),
                    Paragraph(Text("On a neighborhood where the real part of the scale exceeds a positive c, the derivative in the scale has norm bounded by the real power of x with exponent the real part of a, times the exponential with exponent minus c times x. This integrable bound gives holomorphy by differentiation under the integral. The positive real scales fix the formula on the whole right half-plane by the analytic identity theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("power-integral-imaginary-abel-limit"),
                DeclarationHandle.Create("D5/S3/Analytic/Laplace/ComplexPowerKernel.tendsto_cpow_laplace_imaginary"),
                H("The Abel boundary at nonzero real frequency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a have positive real part and let the real frequency d be nonzero. Substitute a positive real damping plus i times d for the complex scale. As the damping tends to zero from above, the power integral tends to Gamma of a times the principal power of i times d with exponent minus a.")),
                    Paragraph(Text("The principal power is continuous at i times d because d is nonzero. For separated supports with x below y, take d to be the pointwise gap y minus x. In the tensor experiment the order is seven halves, giving the phase with exponent minus seven pi i over four and inverse power seven halves of the gap. In the trace experiment the orders are three halves and five halves, giving exponents minus three pi i over four and minus five pi i over four with the corresponding inverse powers. [Trace calculation](https://github.com/the-omega-institute/trureturing-experiments/blob/a56d182d2070c25fe5545f950710289cffc7855c/experiments/quantum-geometry/curved-signed-trace-noise/README.md) · [Tensor calculation](https://github.com/the-omega-institute/trureturing-experiments/blob/2b51b3fd37a37f87c1d9ad8aff6764e4e0c4f696/experiments/quantum-geometry/curved-signed-tt-noise/README.md)"))),
                DescribeRole.Theorem)), []));
}
