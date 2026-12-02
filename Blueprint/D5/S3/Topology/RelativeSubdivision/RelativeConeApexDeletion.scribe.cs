using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.RelativeSubdivision;

internal sealed class RelativeConeApexDeletionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/RelativeSubdivision/RelativeConeApexDeletion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The complement of the distinguished apex",
        H("The complement of the distinguished apex"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-apex-complement-folds"),
            DeclarationHandle.Create($"{Module}.apex_complement_deletions"),
            H("The complement of the distinguished apex folds to the retained base at every depth"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(
                "At the next relative depth, the distinguished apex is the label of the preceding apex singleton. "
                + "Remove this label and erase the preceding apex from all remaining carriers. "
                + "Lift the dominated deletions from the previous depth to reach the retained base."))),
            DescribeRole.Theorem))));
}
