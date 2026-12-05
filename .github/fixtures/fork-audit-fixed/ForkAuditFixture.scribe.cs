using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ForkAudit;

internal sealed class ForkAuditFixtureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The readout records a Boolean state.",
        H("Fork audit fixture"),
        Blocks(Describe.Lean(
            DescribeId.Create("fork-audit-readout"),
            DeclarationHandle.Create("D5/S3/ForkAudit/Fixture.readout"),
            H("Readout"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The readout returns the singleton list containing the state."))),
            DescribeRole.Definition))));
}
