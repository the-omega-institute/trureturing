using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingOriginalIndicator;

internal sealed class DingASevenDigitModelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    private static DocumentBlock Definition(string id, string name, string heading, string text,
        AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(heading),
            StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(text))),
            DescribeRole.Definition);

    private static DocumentBlock Formula(string id, string name, string heading, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(text))), DescribeRole.Lemma);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The published modulus-seven indicator recurrence has a sixteen-coordinate digit model.",
        H("Digit coordinates of Ding’s modulus-seven indicator sequence"),
        Blocks(
            Definition("modulus-seven-even", "evenDigit", "Even digit matrix",
                "For an active pair (u, v), the even child is (u, u + v). The divisible block "
                + "retains its first entry. The initial coordinate is fixed.",
                AssessedProvenance.FromRepo(Source)),
            Definition("modulus-seven-odd", "oddDigit", "Odd digit matrix",
                "An active pair becomes (u + v, v). If u + v is divisible by seven, "
                + "the target stores u + v in the divisible block. The divisible block doubles "
                + "its first entry. The initial coordinate enters the pair (1, 1).",
                AssessedProvenance.FromRepo(Source)),
            Definition("modulus-seven-state", "digitVector", "Source digit coordinates",
                "The initial coordinate is one at index zero. At positive indices, the terms "
                + "of Equation (10.1) occupy one of seven two-coordinate blocks or the divisible block. The active "
                + "blocks store the consecutive pair (u, v) in order of the residue v/u "
                + "modulo seven, from 0 to 6.",
                AssessedProvenance.FromRepo(Source)),
            Formula("modulus-seven-even-law", "digitVector_even", "Even transition",
                "For every natural index, the even matrix sends the digit vector at that "
                + "index to the vector at twice the index."),
            Formula("modulus-seven-odd-law", "digitVector_odd", "Odd transition",
                "For every natural index, the odd matrix sends the digit vector at that "
                + "index to the vector at twice the index plus one."),
            Definition("modulus-seven-output", "output", "Output row",
                "The row selects the seven active first entries and the divisible first entry.",
                AssessedProvenance.FromRepo(Source)),
            Formula("modulus-seven-output-law", "digitVector_read", "Readout of the source value",
                "The output row recovers the rational cast of every term of the original sequence."))));
}
