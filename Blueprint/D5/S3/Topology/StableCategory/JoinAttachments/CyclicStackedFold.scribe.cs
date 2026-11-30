using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class CyclicStackedFoldDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedFold";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Contiguity of folds in cyclic windows",
        H("Contiguity of folds in cyclic windows"),
        Blocks(Describe.Lean(
            DescribeId.Create("cyclic-stacked-small-window-fold"),
            DeclarationHandle.Create($"{Module}.fold_in_windows"),
            H("Small supports fold within their original windows"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Change one source vertex at a time. Each comparison adds at most one vertex, and the union still fits the same window."))),
            DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("cyclic-stacked-folded-subcone"),
            DeclarationHandle.Create($"{Module}.categorical_folded_subcone"),
            H("Nested carriers contract a folded subcone"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Pull the nested carrier at the image of a vertex back along the fold and apply the embedded subcone criterion."))),
            DescribeRole.Theorem))));
}
