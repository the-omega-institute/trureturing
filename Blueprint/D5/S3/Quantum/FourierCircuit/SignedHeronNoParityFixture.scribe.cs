using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class SignedHeronNoParityFixtureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Born-sector countermodel to edge-local parity",
        H("Exact Born-sector countermodel to edge-local parity"), Blocks(
            Describe.Lean(DescribeId.Create("mub-born-sector-heron-no-parity"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/SignedHeronNoParityFixture.allStrictSigned"),
                H("All signed edge-local slacks are strict in the exact fixture"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Despite strict edge-local Born constraints, the exact frame has no matching parity. A modular audit independently rejects the global phase branch."))), DescribeRole.Theorem))));
}
