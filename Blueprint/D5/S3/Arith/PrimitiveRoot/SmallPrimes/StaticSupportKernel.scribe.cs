using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PrimitiveRoot.SmallPrimes;
internal sealed class StaticSupportKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Natural-row checking with packed support", H("Natural-row checking with packed support"), Blocks(
            Paragraph(Text("The support predicate reads 1024-position natural bit masks through a balanced binary tree. The bit indexed by (n−3)/2 belongs to the odd slot n. Support bits carry no primality assumption.")),
            Describe.Lean(DescribeId.Create("static-support-raw-block-append"),
                DeclarationHandle.Create("D5/S3/Arith/PrimitiveRoot/SmallPrimes/StaticSupportKernel.rawBlock_append"),
                H("Exact adjacent block composition"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Both lengths and the precise second-block offset are retained when two successful natural-row lists are concatenated."))), DescribeRole.Theorem)
        )));
}
