using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class CoordinateDerivativeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinate derivatives of polynomial evaluation",
        H("Coordinate derivatives of polynomial evaluation"), Blocks(
            Describe.Lean(DescribeId.Create("polynomial-coordinate-derivative"),
                DeclarationHandle.Create("D5/S3/Analytic/Polynomial/CoordinateDerivative.has_deriv_at_eval_update"),
                H("Analytic derivative along a single coordinate"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a multivariate polynomial over a nontrivially normed field with decidable equality on the index type, vary one coordinate of the evaluation point. At every parameter value the analytic derivative is evaluation of the formal partial derivative at the updated point. Substituting a univariate indeterminate for the chosen coordinate and constants for the other coordinates gives a polynomial whose derivative equals the same substitution applied to the formal partial."))),
                DescribeRole.Theorem))));
}
