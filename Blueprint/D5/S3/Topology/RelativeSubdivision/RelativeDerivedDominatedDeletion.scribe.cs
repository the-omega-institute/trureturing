using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.RelativeSubdivision;

internal sealed class RelativeDerivedDominatedDeletionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dominated deletions in relative derived subdivisions",
        H("Dominated deletions in relative derived subdivisions"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-derived-dominated-deletion"),
            DeclarationHandle.Create($"{Module}.relativeDerived_deletions"),
            H("Deleting a dominated exterior vertex lifts to dominated deletions"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(
                "First enlarge exterior carriers by the dominator in decreasing size. "
                + "Fold a carrier onto the old dominator when erasing the deleted vertex leaves a retained face. "
                + "For all remaining carriers, erase the deleted vertex in increasing carrier size. "
                + "The retained faces stay fixed, including when the retained subcomplex is not induced."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("relative-derived-final-carrier-selector"),
                DeclarationHandle.Create($"{Module}.relativeDerived_final_selector"),
                H("A lifted strong collapse selects an old vertex from the final carrier image"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
                Blocks(Paragraph(Text(
                    "Track the image of each exterior carrier under the corresponding old fold. "
                    + "Moving a label to a retained dominator preserves containment in that image. "
                    + "The terminal vertex is therefore selected from the final carrier."))),
                DescribeRole.Theorem))));
}
