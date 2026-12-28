using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenFalseTateProductDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GoldenFalseTateProduct", H("GoldenFalseTateProduct exact theorem scope"), Blocks(
            Describe.Lean(DescribeId.Create("odd-double-recover"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenFalseTateProduct.odd_double_recover"),
                H("Odd double recover"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Odd-order additive group recovery by doubling and its explicit inverse."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-product"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenFalseTateProduct.reflection_product"),
                H("Reflection product"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An actual reflection-invariant subgroup of two odd cyclic groups splits into its coordinate projections."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("paired-sign-noncancellation"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenFalseTateProduct.paired_sign_noncancellation"),
                H("Paired sign noncancellation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Opposite reflection signs prevent cancellation in the stated additive setting."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniformizer-row-inverts"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenFalseTateProduct.uniformizer_row_inverts"),
                H("Uniformizer row inverts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The consecutive uniformizer discriminant rows determine the next jump arithmetically."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed-herbrand-closed"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenFalseTateProduct.mixed_herbrand_closed"),
                H("Mixed herbrand closed"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact mixed Herbrand arithmetic identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed-discriminant-closed"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenFalseTateProduct.mixed_discriminant_closed"),
                H("Mixed discriminant closed"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite mixed discriminant sum has the stated closed arithmetic form."))), DescribeRole.Theorem))));
}
