using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class TransverseSchurSlopeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positive two-source weighted variance controls the slope after the auxiliary variable is eliminated.",
        H("Sharp transverse Schur slope bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-schur-slope"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/TransverseSchurSlope.sharp_schur_slope"),
                H("A lower slope bound independent of static mixing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a, b and d be differentiable at the specified real point and assume d is nonzero there. The derivative of a minus b squared divided by d equals the derivative quadratic form on the vector with coordinates one and minus b divided by d.")),
                    Paragraph(Text("Suppose the derivative quadratic form in a free second coordinate dominates a positive scale times the sum of two squared differences with positive weights. If the two comparison centers are distinct, the Schur derivative is at least the scale times the product of the weights and the squared separation, divided by the sum of the weights. This bound is positive.")),
                    Paragraph(Text("Completing the comparison square around the weighted average of the two centers gives its exact minimum. Applying the estimate to the constrained vector removes dependence on the static mixed entry. The spectral logarithm identifying the comparison matrix belongs to the separate matter calculation."))),
                DescribeRole.Theorem)
        ), []));
}
