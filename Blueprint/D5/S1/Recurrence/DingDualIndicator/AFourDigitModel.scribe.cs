using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingAFourDigitModelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.";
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
        "The published modulus-four indicator recurrence has a twelve-coordinate digit model.",
        H("Digit coordinates of Ding’s modulus-four indicator sequence"),
        Blocks(
            Definition("modulus-four-recurrence", "aFour", "Original indicator recurrence",
                "The seeds are 0 and 1. The even term repeats the predecessor at half the index. "
                + "The odd term at 2n + 1, for n positive, adds a₄(n) to a₄(n) when four divides "
                + "a₄(n), and to a₄(n + 1) otherwise. https://arxiv.org/html/2612.17056v2#S10.E1",
                AssessedProvenance.FromLiterature(Source)),
            Definition("modulus-four-even", "evenDigit", "Even digit matrix",
                "For an active pair (u, v), the even child is (u, u + v). The divisible block "
                + "retains its first entry. The initial coordinate is fixed.",
                AssessedProvenance.FromRepo(Source)),
            Definition("modulus-four-odd", "oddDigit", "Odd digit matrix",
                "An active pair becomes (u + v, v). If u + v is divisible by four, "
                + "the target stores u + v in the divisible block. The divisible block doubles "
                + "its first entry. The initial coordinate enters the pair (1, 1).",
                AssessedProvenance.FromRepo(Source)),
            Definition("modulus-four-state", "digitVector", "Source digit coordinates",
                "The initial coordinate is one at index zero. Positive indices occupy one "
                + "of five two-coordinate blocks or the single divisible block. The active "
                + "residue pairs modulo four, up to multiplication by a unit, are "
                + "(1, 0), (1, 1), (1, 2), (1, 3) and (2, 1).",
                AssessedProvenance.FromRepo(Source)),
            Formula("modulus-four-even-law", "digitVector_even", "Even transition",
                "For every natural index, the even matrix sends the digit vector at that "
                + "index to the vector at twice the index."),
            Formula("modulus-four-odd-law", "digitVector_odd", "Odd transition",
                "For every natural index, the odd matrix sends the digit vector at that "
                + "index to the vector at twice the index plus one."),
            Definition("modulus-four-output", "fullOutput", "Output row",
                "The row selects the five active first entries and the divisible first entry.",
                AssessedProvenance.FromRepo(Source)),
            Formula("modulus-four-output-law", "digitVector_read", "Readout of the source value",
                "The output row recovers the rational cast of every term of the original sequence."))));
}
