using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagTerminalSuffixDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagTerminalSuffix";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed terminal decoder recovers the ordinary letter suffix written at halt.",
        H("Read the ordinary suffix of the bi-tag terminal tape"),
        Blocks(
            Describe.Lean(DescribeId.Create("decode-ordinary-suffix"),
                DeclarationHandle.Create($"{Module}.decode_ordinary_suffix"),
                H("Read the produced terminal suffix"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The synchronized halt writes the letters in their ordinary representation, "
                    + "presents a positive marker between the two separators and the letters, and allows exterior "
                    + "blanks. Reversing the ordinary blocks identifies this suffix with the terminal "
                    + "decoder's exact input layout."))), DescribeRole.Theorem))));
}
