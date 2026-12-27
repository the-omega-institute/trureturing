using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagTerminalReadoutDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagTerminalReadout";

    private static DocumentBlock Result(string id, string declaration, string heading,
        string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recover bi-tag data from a delimited terminal tape with ordinary or extended letter blocks.",
        H("Read the complete terminal tape of the bi-tag machine"),
        Blocks(
            Result("ordinary-and-special-letters", "readLetter_length", "Read a letter in either representation",
                "A normal letter has length eight times its index plus three. An extended letter has "
                + "the additional alphabet offset and remainder five. Dividing by eight and testing "
                + "the range recovers the same letter in both cases."),
            Result("decode-terminal-layout", "decode_terminal", "Read back a delimited terminal payload",
                "The decoder scans from the far end and consumes the final three zero bits. Each "
                + "preceding letter block is read at its delimiter. The paired delimiter separates "
                + "the payload from the program text. The returned tag is the distinguished last "
                + "tag. The proof requires the stated tape shape."),
            Result("decode-ordinary-suffix", "decode_ordinary_suffix", "Read the produced terminal suffix",
                "The synchronized halt writes the letters in their ordinary representation, presents "
                + "a positive marker between the two separators and the letters, and allows exterior "
                + "blanks. Reversing the ordinary blocks identifies this suffix with the terminal "
                + "decoder's exact input layout."),
            Result("word-observation", "word_observation_iff", "Preserve terminal observations on the word tape",
                "At the same fuel, the compiled word table and the original machine give the "
                + "same decoded payload whenever the readout succeeds. This uses the entire tape "
                + "encoding and does not assume that every source dataword reaches a terminal layout."))));
}
