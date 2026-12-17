using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellLaboratoryTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The terminal gate product transports the reader into the initial coordinates.",
        H("Pell laboratory trace under a finite gate product"),
        Blocks(Describe.Lean(
            DescribeId.Create("terminal-trace"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryTransport.terminal_trace"),
            H("Trace transfer for an arbitrary rational reader"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Move the terminal gate product from the laboratory density to the reader under the trace. The chronological product applies the first listed gate first."))),
            DescribeRole.Theorem))));
}
