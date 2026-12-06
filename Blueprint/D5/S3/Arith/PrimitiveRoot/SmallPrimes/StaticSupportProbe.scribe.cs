using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PrimitiveRoot.SmallPrimes;
internal sealed class StaticSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Static support for prime primitive-root certificates", H("Static support for prime primitive-root certificates"), Blocks(
            Paragraph(Text("Strong induction justifies every supported reference from earlier rows in the same complete prefix. Composite rows reject supported values, and prime rows supply finite prime certificates.")),
            Describe.Lean(DescribeId.Create("static-support-prefix-prime-root"),
                DeclarationHandle.Create("D5/S3/Arith/PrimitiveRoot/SmallPrimes/StaticSupportProbe.prefix_prime_root"),
                H("All primes in the complete prefix"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Primality excludes the proper-divisor alternative. Thus every prime in the checked odd prefix has a smaller prime primitive root."))), DescribeRole.Theorem)
        )));
}
