using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagTerminalSuffixDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagTerminalSuffix";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Decode the ordinary letter suffix of a tape with the specified terminal layout.",
        H("Read the ordinary suffix of the bi-tag terminal tape"),
        Blocks(
            Describe.Lean(DescribeId.Create("decode-ordinary-suffix"),
                DeclarationHandle.Create($"{Module}.decode_ordinary_suffix"),
                H("Decode the specified terminal suffix"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive tag count, the decoder returns the last tag and the ordinary "
                    + "letters in order when the complete tape has the specified layout. The right half starts "
                    + "with a blank and arbitrary earlier cells, then has two separators, a positive run of zero bits, "
                    + "a separator, the ordinary letter blocks, and three zero bits. The left half and the number "
                    + "of far-right padding blanks are arbitrary."))), DescribeRole.Theorem))));
}
