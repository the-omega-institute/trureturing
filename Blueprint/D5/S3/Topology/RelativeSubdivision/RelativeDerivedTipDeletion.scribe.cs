using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.RelativeSubdivision;

internal sealed class RelativeDerivedTipDeletionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/RelativeSubdivision/RelativeDerivedTipDeletion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strong collapse after removing an exterior singleton label",
        H("Strong collapse after removing an exterior singleton label"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-derived-carrier-deletion-after-singleton"),
            DeclarationHandle.Create($"{Module}.delete_carriers_after_singleton"),
            H("Removing an exterior singleton label lets us erase its vertex from every carrier"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(
                "Process the carriers that still contain the deleted vertex in increasing size. "
                + "Replace each label by its erased carrier if that face is exterior. "
                + "When the erased carrier is retained, replace the label by an old vertex of that face."))),
            DescribeRole.Theorem))));
}
