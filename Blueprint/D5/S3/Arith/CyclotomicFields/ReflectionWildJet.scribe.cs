using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class ReflectionWildJetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First wild jet of actual reflection units",
        H("First wild jet of actual reflection units"), Blocks(
            Describe.Lean(DescribeId.Create("wss-reflection-unit-wild-jet"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionWildJet.reflection_unit_readout"),
                H("A single first-order unit jet reads the anti-unit coordinate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The integral operator collapses to the inverse unit at square-zero precision, separating the wild coordinate from full power tests."))), DescribeRole.Theorem))));
}
