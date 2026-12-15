using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.VincularStack;

internal sealed class AdjacentPeakMachineDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Words/zhao2024vincular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The adjacent peak stack gives a pattern-avoidance characterization of its sortable inputs.",
        H("Sortable Inputs of the Adjacent Peak Stack"),
        Blocks(
            Node("adjacent-peak-stack-pattern-avoidance", "The sortable inputs", "peak_sortable_iff_avoid",
                "For each word with distinct natural-number entries, the stack output avoids 231 if and only "
                + "if the input avoids 1324 and 2314. The adjacent stack guard agrees with its classical "
                + "counterpart. At each new left-to-right minimum the stack emits the entries above the previous "
                + "minimum. The resulting blocks must each avoid 213 and their output concatenation must decrease."),
            Node("adjacent-peak-pattern-sublist", "Pattern containment in a subword", "has1324Or2314_mono",
                "A witness for either forbidden pattern in a subword remains a witness in the whole word.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
