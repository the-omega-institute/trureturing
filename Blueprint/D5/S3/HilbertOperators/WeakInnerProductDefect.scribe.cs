using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class WeakInnerProductDefectDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weak pairing limits bound the squared inner-product defect by residual norm losses.",
        H("Weak inner-product defect"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weak-inner-product-defect"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/WeakInnerProductDefect.weak_inner_product_defect"),
                H("The weak pairing defect is bounded by the product of squared norm deficits"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume two vector families have the given opposite-oriented weak scalar pairings, squared norm limits A and B, and an inner-product limit c along a nontrivial filter.")),
                    Paragraph(Text("The squared norm of the residual pairing limit is bounded by the product of the two limiting squared norm deficits. Expand both residuals, apply Cauchy-Schwarz, and pass the inequality through the limits.")),
                    Paragraph(Text("For weak Galerkin propagator limits the residual norm deficits are escaped occupation squared norms."))),
                DescribeRole.Theorem)
        ), []));
}
