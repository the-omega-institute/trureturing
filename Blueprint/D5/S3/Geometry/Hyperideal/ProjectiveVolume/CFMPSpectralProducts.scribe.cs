using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPSpectralProductsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPSpectralProducts", H("Exact six-mode stiffness product bounds"), Blocks(
            Describe.Lean(DescribeId.Create("spectral-product-lower"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSpectralProducts.spectral_product_lower"),
                H("Six-mode product lower bounds"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Six positive mode values with the stated determinant lower bound, the inverse square-root upper bound on the first mode, and square-root upper bounds on the other five satisfy the two explicit complementary lower bounds. This is the exact scalar product step in the spectral argument, not a formalized spectral or geometric derivative theorem."))), DescribeRole.Theorem))));
}
