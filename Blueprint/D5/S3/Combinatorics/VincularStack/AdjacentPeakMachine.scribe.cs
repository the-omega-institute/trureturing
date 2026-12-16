using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.VincularStack;

internal sealed class AdjacentPeakMachineDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine.";
    private static readonly LibraryNoteRef Classical = LibraryNoteRef.Create(
        "D5/L/PermutationPatterns/baril2020tworestrictedstacks");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The adjacent peak stack gives a pattern-avoidance characterization of its sortable inputs.",
        H("Sortable Inputs of the Adjacent Peak Stack"),
        Blocks(
            Node("adjacent-peak-stack-pattern-avoidance", "The sortable inputs", "peak_sortable_iff_avoid",
                "For each word with distinct natural-number entries, the stack output avoids 231 if and only "
                + "if the input avoids 1324 and 2314. The two push guards agree whenever the incoming value "
                + "is absent from the tail below the top of the stack. During a run on distinct entries, "
                + "the unread input and the stack stay disjoint, which gives this hypothesis at every push. "
                + "Split the input at its left-to-right minima. Every input block must avoid 213, "
                + "including the block after the final minimum. "
                + "The concatenation of the corresponding outputs from the 12-stack must be decreasing. "
                + "The full output of the first stack then avoids 231, so the second stack sorts it. "
                + "Baril and coauthors give the classical characterization in Section 3. The transfer to "
                + "the adjacent rule is derived here."),
            Node("adjacent-peak-pattern-sublist", "Pattern containment in a subword", "has1324Or2314_mono",
                "On any list, a four-entry subword satisfying a less than b, c less than b, and b less than d "
                + "keeps those inequalities in the whole list. Under distinctness the two possible orders of a "
                + "and c give classical 1324 and 2314.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Classical),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
