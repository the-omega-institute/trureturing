using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace;

internal sealed class ActualPoissonProductDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonProduct";

    private const string SingleWidth =
        "D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With two or more positive Poisson spectral factors the prime-power corners occur in a higher derivative.",
        H("Prime-power jumps with product weights"),
        Blocks(
            Describe.Lean(DescribeId.Create("product-weighted-trace"),
                DeclarationHandle.Create(Module + ".productTrace"),
                H("Product weights on one zero occurrence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Multiply the inverse factors 1/(r + gamma^2) for a positive squared width r "
                    + "and a list of further positive squared widths. Apply the product to each "
                    + "signed zeta zero occurrence with its analytic multiplicity before summing "
                    + "cos(gamma*t). The list may contain repeated widths."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("product-weighted-prime-power-jumps"),
                DeclarationHandle.Create(Module + ".primePowerJumps"),
                H("Order, sign, and location of the corners"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Analytic/polak2026finiterobinca")),
                Blocks(
                    Paragraph(Text(
                        "With m factors the trace has 2(m-1) continuous derivatives on the real line. "
                        + "On the positive half-line that last derivative is differentiable precisely "
                        + "away from log(q) for prime powers q. Both one-sided slopes exist at "
                        + "log(q). The right slope minus the left is (-1)^(m-1) Lambda(q)/sqrt(q).")),
                    Paragraph(Text(
                        "A summable single-width resolvent bounds the differentiated series "
                        + "uniformly through order 2(m-1). At the highest order, each extra factor "
                        + "of squared width a contributes gamma^2/(a + gamma^2). For x = gamma^2, x times one minus "
                        + "the product of these ratios is bounded by the sum of their squared "
                        + "widths. This gives a differentiable correction to the signed single-width "
                        + "trace. The slopes of the correction cancel in the right-minus-left difference. "),
                        Ref(SingleWidth)),
                    Paragraph(Text(
                        "The frozen riemannHypothesis theorem in D5.S3.Zeros.GRH places the actual "
                        + "zero occurrences on the critical line. The declaration actual_cosine_hasSum "
                        + "uses this placement for the arithmetic width-one-half baseline in the "
                        + "single-width classifier. Polak's equations (8.4) and (8.12) give the "
                        + "width-one-half single-factor jump.")),
                    Paragraph(Text(
                        "The derivative of order 2(m-1) and its one-sided slopes refer to the complete "
                        + "unnormalized population trace. Finite spectral truncation and sampled "
                        + "derivatives require their own error bounds."))),
                DescribeRole.Theorem))));
}
