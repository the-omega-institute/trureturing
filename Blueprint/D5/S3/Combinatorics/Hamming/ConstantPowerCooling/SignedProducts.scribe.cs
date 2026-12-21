using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class SignedProductsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SignedProducts.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Slope products from affine double covers.",
        H("Projecting the slope ratios"),
        Blocks(
            Describe.Lean(DescribeId.Create("signed-products"),
                DeclarationHandle.Create(Prefix + "signed_products"),
                H("Cross products agree up to sign"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each pair of distinct rows, assume a double cover by fourteen affine lines with slope multiplicities given by the weighted column ratios. Summing over each pair of opposite slopes gives a multiple of seven. Projected balance separates the ternary entries into row and column terms. Thus the two diagonal products of any two by two submatrix agree up to sign."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ProjectedBalance"))]));
}
