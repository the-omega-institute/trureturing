using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CleanHandshake;

internal sealed class CleanHandshakeCompleteDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/CleanHandshake/Complete.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/byrne2026cleanhandshake");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least used-glove cost on a complete graph with n positive players is n minus one.",
        H("Byrne–Sherwood–Wilmarth Conjecture 2"),
        Blocks(
            Node("complete-costs", "Costs of complete-graph schedules", "completeCosts",
                "A natural number is a possible cost if some glove type has a schedule of that cost on the complete graph and the schedule has a clean trace.",
                DescribeRole.Definition),
            Node("lower-bound", "Complete-graph lower bound", "clean_complete_lower_bound",
                "Every clean schedule uses at least one fewer glove than there are players. Join the two owners of each used glove, assigning the distinguished vertex to an untouched side. With too few gloves, the component count gives two unmarked players, one for the first-touch marks and one for the last-touch marks. Their prescribed handshake must use two distinct physical gloves because all direct touches of one glove lie in a single component. The union transfers a persistent label from the first component to a side touched later in the second, which contradicts cleanliness.",
                DescribeRole.Theorem),
            Node("complete-glove-number", "Exact glove number", "complete_glove_number",
                "For every positive n, the least cost for the complete graph on n players is n minus one. The matching construction gives each player except the last one glove, schedules every pair of those players first, and then schedules their single-glove handshakes with the last player. Each edge is scheduled exactly once. The one-player schedule has no moves and uses zero gloves.",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("byrne-sherwood-wilmarth-clean-handshake-conjecture-2"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string title, string name, string prose,
        DescribeRole role, OpenProblemResolutionClaim? claim = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, claim);
}
