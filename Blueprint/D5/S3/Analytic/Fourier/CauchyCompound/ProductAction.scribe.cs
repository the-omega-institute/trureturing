using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class ProductActionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompound/ProductAction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinate factorization of the continued Cauchy kernel.",
        H("Coordinate factorization of the continued Cauchy kernel"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-actual-scalar-integral"),
                DeclarationHandle.Create(Prefix + "continuedCauchyScalarOp_ae"),
                H("The scalar operator is the continued Cauchy integral"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The scalar operator integrates the exact signed kernel on the open interval with "
                    + "restricted Lebesgue measure. Its square-integrable kernel is the degree-one instance of "
                    + "the cube kernel under the measure-preserving evaluation map."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-actual-product-action"),
                DeclarationHandle.Create(Prefix + "continuedCauchyProductOp_eq_actOn"),
                H("All coordinate actions give the exact Cauchy product operator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a simple product input, Fubini factors its product-kernel integral into the product "
                    + "of the scalar Cauchy integrals. Density identifies the two bounded operators on the "
                    + "entire cube. The parameter ranges over the closed interval from minus N to N, including "
                    + "both endpoints."))),
                DescribeRole.Theorem))));
}
