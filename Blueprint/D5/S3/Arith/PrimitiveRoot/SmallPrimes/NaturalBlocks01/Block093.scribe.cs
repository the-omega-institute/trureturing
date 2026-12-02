using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PrimitiveRoot.SmallPrimes.NaturalBlocks01;
internal sealed class NaturalBlock093Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Natural certificates from 3047427", H("Natural certificates from 3047427"), Blocks(
            Describe.Lean(DescribeId.Create("natural-prime-root-block-093"),
                DeclarationHandle.Create("D5/S3/Arith/PrimitiveRoot/SmallPrimes/NaturalBlocks01/Block093.checked093"),
                H("Complete consecutive odd slots"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The list contains exactly 16384 rows, one for each odd integer from " +
                    "3047427 through 3080193. Every composite row supplies a proper " +
                    "divisor and excludes its support bit. Every prime row checks smaller " +
                    "supported root and factor references, complete factor stripping, and " +
                    "the returning and nonreturning modular powers. Strong induction on " +
                    "the complete prefix justifies those references."))), DescribeRole.Theorem))));
}
