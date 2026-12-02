using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class LongLinkConeFoldDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative folds across a long link",
        H("Relative folds across a long link"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("nonadjacent-link-tips-give-a-relative-fence"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/LongLinkConeFold.relative_fence_of_nonadjacent_link_tips"),
                H("A long link cone folds across its two incident facets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("The two neighbours of the cut index are nonadjacent in the link. Each face supported on the common vertices therefore lies in one of the two retained facets. Inserting a centre vertex into the common trace supplies the relative order fence. Iterating the folds handles arbitrarily many long link cycles."))),
                DescribeRole.Theorem))));
}
