using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class TwoQuadraticWickCostDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two positive quadratic probes have a sharp joint centered Wick cost in whitened canonical coordinates.",
        H("The Wick cost of two positive quadratics"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-quadratic-wick-cost"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/TwoQuadraticWickCost.two_quadratic_cost"),
                H("The sharp joint centered cost after whitening"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In a nondegenerate canonical pair, the two quadratic matrices are diagonal with entries given by the positive square root of g twice and by positive u and v. Normalize the centered covariance to make its determinant lower bound one. The determinant compatibility law is reused from the opposite-shear covariance calculation.")),
                    Paragraph(Text("To obtain the minimum, take the square root of the sum of (g minus uv) squared and g times (u plus v) squared. Subtract (g plus uv), then multiply the entire difference by the squared commutator magnitude. The proof balances the weighted diagonal terms while keeping determinant uncertainty.")),
                    Paragraph(Text("Equality requires zero cross covariance, unit determinant and equality of the two weighted diagonal squares. A positive diagonal covariance attains the bound, which vanishes exactly when u equals v."))),
                DescribeRole.Theorem)
        ), []));
}
