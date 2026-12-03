using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class MultiplicityInversionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/MultiplicityInversion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Identifiability from the continuous Nyman coefficient",
        H("Recovering the multiplicity weights"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weights-from-coefficient"),
                DeclarationHandle.Create(Module + ".weights_eq_of_coefficient_eq"),
                H("Uniqueness from the complete coefficient curve"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each nonnegative weight sequence of finite first moment, "
                        + "evaluate the coefficient at zero to recover four π times that moment. "
                        + "The continuous depth map carries the endpoints zero and one to "
                        + "themselves and reaches each depth between them. Equality of coefficients "
                        + "therefore gives equality of the full-line deficit integrals.")),
                    Paragraph(Text(
                        "The Abel composition gives equal cumulative integrals of the profiles "
                        + "weighted by y to the power −3/2. The first moment bounds each "
                        + "weighted profile by an integrable multiple of y to the power −1/2. "
                        + "The profile series is uniformly convergent on [0, 1], so differentiation "
                        + "recovers the weighted profile at each interior depth. The weight there "
                        + "is positive, and continuity extends equality to the endpoints.")),
                    Paragraph(Text(
                        "The endpoint y = 1 reads the total mass. Subtract the common mass "
                        + "from the values at y = 1 − q to obtain equal generating series for "
                        + "0 < q < 1. After the earlier coefficients cancel, divide their "
                        + "difference by the first remaining power of q. The remaining tail is "
                        + "bounded in absolute value by q times its absolute coefficient sum, "
                        + "so the right limit at zero identifies the next coefficient.")),
                    Paragraph(Text(
                        "The conclusion uses exact equality over the whole interval and allows "
                        + "arbitrary nonnegative weights with finite first moment. The separate "
                        + "Poisson energy theorem supplies this coefficient for the shifted "
                        + "ξ quotient at each fixed positive Cauchy scale. "
                        + "Quantitative error bounds for inversion and recovery from finite "
                        + "samples are separate mathematical questions."))),
                DescribeRole.Theorem)),
        []));
}
