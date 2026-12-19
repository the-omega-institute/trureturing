using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellLaboratoryDyadicBlockTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real block coordinates for the chronological Pell laboratory fold.",
        H("Pell block transport"),
        Blocks(Describe.Lean(
            DescribeId.Create("block-coordinates"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicBlockTransport.BlockCoordinates"),
            H("Five coordinates describe the native Pell block"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("At each prefix, pull the native gate product back to the Pell block coordinates. The inverse image of laboratory row zero determines which coordinate pairs the pinch mixes. Squaring stays in the symmetric two-by-two and diagonal two-by-two blocks.")),
                Paragraph(Text("The original integral seed is twice the embedded block seed. The positive scale satisfies a(0) = 2 and a(n+1) = 16 a(n)^2. For a physical retention in [0, 1], the real block fold has positive trace, and its four normalized reader coordinates lie in [0, 1]. The residue exclusion uses these bounds to constrain the terminal reader."))),
            DescribeRole.Definition))));
}
