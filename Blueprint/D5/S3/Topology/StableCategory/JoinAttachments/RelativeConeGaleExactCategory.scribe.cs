using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeGaleExactCategoryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeGaleExactCategory";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact stable category for relative cones on Gale boundaries",
        H("Exact stable category for relative cones on Gale boundaries"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-even-gale-exact"),
            DeclarationHandle.Create($"{Module}.evenBoundary_stable_category_two"),
            H("The even Gale boundary has a relative cone of stable category two"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Cut the cyclic order at the excluded vertex and pair an interval containing the prescribed vertex. "
                + "This produces a facet that separates the two vertices. "
                + "Facet separation excludes one categorical piece at every ordinary subdivision depth."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("relative-cone-odd-gale-exact"),
            DeclarationHandle.Create($"{Module}.oddBoundary_stable_category_two"),
            H("The odd Gale boundary has a relative cone of stable category two"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Choose an odd interval after cutting the cyclic order. "
                + "An extremal vertex supplies the root, and the remaining vertices can be paired on the two sides of the wrap. "
                + "The resulting separating facets give the lower bound at every ordinary subdivision depth."))),
            DescribeRole.Theorem))));
}
