using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CleanHandshake;

internal sealed class CleanHandshakeModelDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/CleanHandshake/Model.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/byrne2026cleanhandshake");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite clean handshake schedules and their label traces.",
        H("Clean handshake schedules"),
        Blocks(
            Node("schedule", "Finite handshake schedule", "Schedule",
                "A finite simple graph prescribes the unordered player pairs. A schedule has one slot per edge, with a unique slot covering each edge. Each move gives the inside oriented side of each worn glove.", DescribeRole.Definition),
            Node("transition", "Set-union transition", "Move.Transition",
                "Directly touched sides gain the touching player's label. A two-glove move takes the union of the outside labels on both outside sides. Sides outside the move retain their labels. If the two inside sides are opposite sides of the same glove, all of the equations apply simultaneously.", DescribeRole.Definition),
            Node("trace", "Clean trace", "Schedule.CleanTrace",
                "Every side starts with the empty set. The labels obey every step equation, and before a direct touch the labels on that side must be a subset of the touching player's singleton.", DescribeRole.Definition),
            Node("cost", "Used-glove cost", "Schedule.cost",
                "Count the physical gloves appearing in the moves, with each glove counted once.", DescribeRole.Definition),
            Node("touch-owner", "Direct-touch ownership", "Schedule.CleanTrace.touch_unique",
                "Any two direct touches of one oriented side have the same player. A label added by a direct touch persists and prevents a different player from directly touching that side later.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string name, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(),
            role == DescribeRole.Definition ? AssessedProvenance.FromLiterature(Source)
                : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
