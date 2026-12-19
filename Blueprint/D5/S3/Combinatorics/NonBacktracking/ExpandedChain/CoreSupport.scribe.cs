using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class CoreSupportDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreSupport.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite doubly stochastic matrix has no one-way flow across a directed-reachability cut.",
        H("Balance and support connectivity"),
        Blocks(
            Describe.Lean(DescribeId.Create("irreducible-of-connected-support"),
                DeclarationHandle.Create(Prefix + "irreducible_of_connected_support"), H("Weak to directed reachability"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("When the positive support is weakly connected, zero flow out of a reachable set forces zero flow into it by balance, proving irreducibility."))), DescribeRole.Theorem))));
}
