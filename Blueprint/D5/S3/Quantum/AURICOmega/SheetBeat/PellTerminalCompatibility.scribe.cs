using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellTerminalCompatibilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A native gate word preserving the signed center axis restricts the final comoving pinch to two rows.",
        H("Compatible terminal rows for the Pell center axis"),
        Blocks(Describe.Lean(
            DescribeId.Create("pell-terminal-compatible-row-of-center-axis"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellTerminalCompatibility.pellTerminalCompatibleRow_of_centerAxis"),
            H("A signed center axis rules out the third terminal row"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Let Q be the third row's center axis and Γ the product of a native gate word. "
                + "If Γ pulls Q back to Q or −Q, the laboratory pinch pulls back to the pinch in Book row 1 or 2, "
                + "with one row for all rational retentions and payload matrices. At zero retention the laboratory pinch "
                + "kills both signs of Q, while the third row retains Q. The conclusion supplies the terminal-row premise used in Appendix J.5."))),
            DescribeRole.Theorem))));
}
