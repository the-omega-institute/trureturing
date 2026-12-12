using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class RareUrnGapArithmeticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arithmetic of rare three-sample urn gaps",
        H("Arithmetic of rare three-sample urn gaps"), Blocks(
            Describe.Lean(DescribeId.Create("urn-rare-signed-residual-gap"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/RareUrnGapArithmetic.residual_gap"),
                H("The integer crossing residual excludes all smaller nonzero magnitudes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact quadratic norm and signed congruences force positive residual at least six and negative magnitude at least eight."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("urn-rare-residual-rays"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/RareUrnGapArithmetic.unbounded_extremal_residuals"),
                H("Both extreme residuals are attained for arbitrarily large integer parameters"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Four explicit Pell unit rays yield the two extremal signed residuals at actual integer occupancies. The connection to optimal total variation and the analytic sharp envelope remains written."))), DescribeRole.Theorem))));
}
