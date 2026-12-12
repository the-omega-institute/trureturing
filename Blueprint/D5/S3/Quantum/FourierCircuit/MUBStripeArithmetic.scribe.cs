using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class MUBStripeArithmeticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact arithmetic of stripe pressure",
        H("Exact arithmetic of stripe pressure"), Blocks(
            Describe.Lean(DescribeId.Create("mub-stripe-pressure-born-obstruction"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MUBStripeArithmetic.stripe_pressure_forbids_born"),
                H("Cleared stripe pressure forces a Born value above the physical bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact coefficient signs and cubic brackets replace Sturm isolation. The physical derivation of the two cleared pressure equations is separate."))), DescribeRole.Theorem))));
}
