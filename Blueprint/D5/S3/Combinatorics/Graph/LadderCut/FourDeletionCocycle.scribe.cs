using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionCocycleDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For n ≥ 5 and the even seam, the integral majority cocycle has unit value on the meeting prism.",
        H("The integral majority cocycle"),
        Blocks(
            Node("majority", "majorityCocycle", "Majority cocycle on the even seam", DescribeRole.Definition,
                "The signed integral majority evaluation is alternating, vanishes on repeated columns, and is closed on tetrahedral faces when the seam is even."),
            Node("unit", "meetingCycleValue_majorityCocycle", "Unit value on the prism", DescribeRole.Theorem,
                "The majority cocycle evaluates to one on the oriented meeting prism."))));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("four-deletion-cocycle-" + id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
