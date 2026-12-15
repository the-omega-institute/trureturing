using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Instruments;

internal sealed class BinaryLudersInverseCoefficientsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Instruments/BinaryLudersInverseCoefficients.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The inverse of the count-law matrix at the first informative length has explicit entries.",
        H("Inverse count coefficients"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("binary-luders-inverse-coefficients"),
                DeclarationHandle.Create(Module + "inverse_entries"),
                H("Signed and absolute inverse entries"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At n + 1 strictly ordered nodes in [0, 1], fix row j and omit its node. "
                        + "The product of the remaining factors (1 − λᵢ)z − λᵢ gives the signed "
                        + "numerators. Divide the coefficient of zᵏ by n choose k and by the "
                        + "product of differences λⱼ − λᵢ over the omitted-node complement.")),
                    Paragraph(Text(
                        "Replacing each factor by (1 − λᵢ)z + λᵢ and taking the absolute value of "
                        + "the difference product gives the absolute entries. Homogenizing the signed "
                        + "product and evaluating at (λ, 1 − λ) yields the Lagrange cardinal polynomial "
                        + "after division by the difference product. "
                        + "[Allen and Kirby, §2.2](https://arxiv.org/abs/2005.03251)")),
                    Paragraph(Text(
                        "If all nodes have distinct fixed relative offsets at scale h and approach one "
                        + "common value, each gap product contributes hⁿ. At the limit the absolute "
                        + "numerators are the coefficients of a single binomial power. They sum to one, "
                        + "including at zero and one. For n ≥ 1, compare a column with a nonzero scaled "
                        + "limit to its neighbor. The signs oppose, so this contrast has order h⁻ⁿ."))),
                DescribeRole.Theorem))));
}
