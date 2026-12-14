using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyDifferentialKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The differential expressions in the affine output and reciprocal input charts agree on the separated Cauchy kernel.",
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
                        "The endpoint quartic has roots 0, a, d + 2a and d + m + 2a. "
                        + "Its potential is twice the square of the distance from the mean of the four endpoints. "
                        + "The two differential expressions agree on the reciprocal of w − u, "
                        + "as seen by differentiating and clearing the cube of the gap. "
                        + "This is the classical finite Hilbert transform differential expression of "
                        + "Katsevich. [Separated transform](https://doi.org/10.1088/0266-5611/26/11/115011) "
                        + "and [the differential form in §4.1](https://ems.press/content/serial-article-files/38577#page=15).")),
                    Paragraph(Text(
                        "For the Appendix H chart, substitute u = a(2 − p) and w = 2a + 1/y. "
                        + "The difference of the two chart expressions on the kernel (1 + apy)⁻¹ "
                        + "is the physical kernel difference divided by y. The expressions use the "
                        + "common scalar subtraction and keep the common positive factor d(d + m). "
                        + "This pointwise result leaves the zero-flux domain, Gram commutation, leading "
                        + "graph and recurrence, and physical transfer open. "
                        + "[Appendix H, Section 1](https://github.com/the-omega-institute/trureturing-books/"
                        + "issues/10437#issuecomment-7697154160)."))),
                DescribeRole.Theorem))));
}
