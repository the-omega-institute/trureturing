using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class LiteralCapPatternDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The original physical cap census yields the whole labeled deficit-ten table",
        H("The original physical cap census yields the whole labeled deficit-ten table"), Blocks(
            Describe.Lean(DescribeId.Create("literal-cap-pattern-exterior-product"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapPattern.physical_product_equals_ordered"),
                H("The actual physical fibers compose into ordered free-site weights"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The only statistics used are the exact original six-probe inventories. Each one-site exterior may differ; one retained cap makes all these inventories identical."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-cap-pattern-deficit-ten-all-cuts"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapPattern.physical_ordered_table_from_cuts"),
                H("Every labeled cap pattern has the exact closed-form weight"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When a cyclic cut leaves at least one of two literal pinned caps, the count depends only on the number of free caps. This gives the three exact weights in the finite extension theorem. It is a specified deficit sector, not a global embedding law."))), DescribeRole.Theorem))));
}
