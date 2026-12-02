using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PrimitiveRoot.SmallPrimes;
internal sealed class StaticSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Static support for prime primitive-root certificates",
        H("Static support for prime primitive-root certificates"), Blocks(
            Paragraph(Text("The common support predicate reads 1024-position natural bit masks " +
                "through a balanced binary tree. Its bits carry no primality assumption: " +
                "successful rows and strict earlier references supply the certificate by induction.")),
            Describe.Lean(DescribeId.Create("static-support-prefix-prime-root"),
                DeclarationHandle.Create("D5/S3/Arith/PrimitiveRoot/SmallPrimes/StaticSupportProbe.prefix_prime_root"),
                H("All primes in the complete prefix"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Primality excludes the proper-divisor alternative. Thus every prime in the checked odd prefix has a smaller prime primitive root."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("static-support-rawBlock-append"),
                DeclarationHandle.Create("D5/S3/Arith/PrimitiveRoot/SmallPrimes/StaticSupportProbe.rawBlock_append"),
                H("Exact adjacent block composition"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Both lengths and the precise second-block offset are retained when two successful natural-row lists are concatenated."))), DescribeRole.Theorem)
        )));
}
