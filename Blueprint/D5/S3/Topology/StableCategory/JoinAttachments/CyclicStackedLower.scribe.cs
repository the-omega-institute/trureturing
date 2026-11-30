using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class CyclicStackedLowerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedLower";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stable lower bound for the original cyclic stacked complexes",
        H("Stable lower bound for the original cyclic stacked complexes"),
        Blocks(Describe.Lean(
            DescribeId.Create("cyclic-stacked-stable-lower"),
            DeclarationHandle.Create($"{Module}.two_le_cyclic_stacked_cover"),
            H("Every ordinary depth requires at least two categorical pieces"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Opposite windows through an original vertex witness undomination. "
                + "Retained-base rigidity then bounds the size of every categorical cover at every ordinary depth."))),
            DescribeRole.Theorem))));
}
