using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingAFiveDigitModelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.";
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
        "The published modulus-five indicator recurrence has a twelve-coordinate digit model.",
        H("Digit coordinates of Ding’s modulus-five indicator sequence"),
        Blocks(
            Definition("modulus-five-recurrence", "aFive", "Original indicator recurrence",
                "The seeds are 0 and 1. The even term repeats the predecessor at half the index. "
                + "The odd term at 2n + 1, for n positive, adds a₅(n) to a₅(n) when five divides "
                + "a₅(n), and to a₅(n + 1) otherwise. https://arxiv.org/html/2612.17056v2#S10.E1",
                AssessedProvenance.FromLiterature(Source)),
            Definition("modulus-five-even", "evenDigit", "Even digit matrix",
                "For an active pair (u, v), the even child is (u, u + v). The divisible block "
                + "retains its first entry. The initial coordinate is fixed.",
                AssessedProvenance.FromRepo(Source)),
            Definition("modulus-five-odd", "oddDigit", "Odd digit matrix",
                "An active pair becomes (u + v, v). If u + v is divisible by five, "
                + "the target stores u + v in the divisible block. The divisible block doubles "
                + "its first entry. The initial coordinate enters the pair (1, 1).",
                AssessedProvenance.FromRepo(Source)),
            Definition("modulus-five-state", "digitVector", "Source digit coordinates",
                "The initial coordinate is one at index zero. Positive indices occupy one "
                + "of five two-coordinate blocks or the single divisible block. The active "
                + "blocks store the consecutive pair (u, v) in order of the residue v/u "
                + "modulo five, from 0 to 4.",
                AssessedProvenance.FromRepo(Source)),
            Formula("first-freezing-index", "first_freezing_index", "First divisible positive index",
                "The first positive index with value divisible by five is 11, with value 5."),
            Formula("modulus-five-even-law", "digitVector_even", "Even transition",
                "For every natural index, the even matrix sends the digit vector at that "
                + "index to the vector at twice the index."),
            Formula("modulus-five-odd-law", "digitVector_odd", "Odd transition",
                "For every natural index, the odd matrix sends the digit vector at that "
                + "index to the vector at twice the index plus one."),
            Definition("modulus-five-output", "fullOutput", "Output row",
                "The row selects the five active first entries and the divisible first entry.",
                AssessedProvenance.FromRepo(Source)),
            Formula("modulus-five-output-law", "digitVector_read", "Readout of the source value",
                "The output row recovers the rational cast of every term of the original sequence."))));
}
