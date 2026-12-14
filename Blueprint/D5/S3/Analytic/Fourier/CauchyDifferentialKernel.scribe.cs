using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyDifferentialKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized Cauchy chart differential expressions agree wherever the reciprocal kernel has a nonzero denominator.",
        H("Differential intertwining of the separated Cauchy kernel"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("separated-cauchy-chart-kernel-intertwining"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyDifferentialKernel.chartKernel_intertwines"),
                H("Pointwise identity in the normalized Cauchy chart"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For real a, d, m, p and y, assume 1 + apy ≠ 0. "
                        + "Differentiate the kernel (1 + apy)⁻¹ in p and y separately and write "
                        + "both differential expressions over (1 + apy)³. Expanding the chart "
                        + "coefficients and their derivatives gives equal polynomial numerators. "
                        + "This also applies at y = 0, where the denominator is 1.")),
                    Paragraph(Text(
                        "On the physical rectangle, a, d and m are positive, p lies in (1, 2), "
                        + "and y lies in ((d + m)⁻¹, d⁻¹). These conditions make 1 + apy positive, "
                        + "so the off-pole identity applies. The coordinates are u = a(2 − p) "
                        + "and w = 2a + 1/y. The chart coefficients use the common scalar subtraction "
                        + "and retain the positive factor d(d + m). "
                        + "This pointwise result leaves the zero-flux domain, Gram commutation, leading "
                        + "graph and recurrence, and physical transfer open. "
                        + "[Appendix H, Section 1](https://github.com/the-omega-institute/trureturing-books/"
                        + "issues/10437#issuecomment-7697154160)."))),
                DescribeRole.Theorem))));
}
