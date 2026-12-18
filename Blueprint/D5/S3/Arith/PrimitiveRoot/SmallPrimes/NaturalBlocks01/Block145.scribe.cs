using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PrimitiveRoot.SmallPrimes.NaturalBlocks01;
internal sealed class NaturalBlock145Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Natural certificates from 4751363", H("Natural certificates from 4751363"), Blocks(
            Describe.Lean(DescribeId.Create("natural-prime-root-block-145"),
                DeclarationHandle.Create("D5/S3/Arith/PrimitiveRoot/SmallPrimes/NaturalBlocks01/Block145.checked145"),
                H("Complete consecutive odd slots"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The list contains exactly 16384 rows, one for each odd integer from " +
                    "4751363 through 4784129. Every composite row supplies a proper " +
                    "divisor and excludes its support bit. Every prime row checks smaller " +
                    "supported root and factor references, complete factor stripping, and " +
                    "the returning and nonreturning modular powers. Strong induction on " +
                    "the complete prefix justifies those references."))), DescribeRole.Theorem))));
}
