using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenReflectionUnitProductDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-reflection unit products and one Hilbert-Ninety coordinate",
        H("Two-reflection unit products and one Hilbert-Ninety coordinate"), Blocks(
            Describe.Lean(DescribeId.Create("golden-reflection-unit-product-exact-index"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.product_index"),
                H("The two signed factors give the reflected product index"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A written signed coinvariant supplier gives the exact sizes of the two cyclic factors in any genuine anti-ray layer; the integer endpoint multiplies these sizes. No golden WSS layer is assumed to exist."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-reflection-unit-product-exponent-coordinate"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenReflectionUnitProduct.ramification_exponent_iff"),
                H("Ramification kills precisely the admissible extension coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two-generator relations turn the exponent condition into exact divisibility of one Hilbert-Ninety coordinate. The actual valuation supplier and Smith interpretation remain written."))), DescribeRole.Theorem))));
}
