using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class CappedCycleTreeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/CappedCycleTree";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stable category of trees of capped cycles",
        H("Stable category of trees of capped cycles"),
        Blocks(
            Theorem("capped-cycle-tip-cofaces", "subset_cap_of_tipEdge",
                "A tip edge confines every coface to its cap",
                "The two tips have cyclic distance two, which identifies their common cap."),
            Theorem("two-cover-of-capped-cycle-tree", "two_cover_of_capped_cycle_gluing",
                "Arbitrary tetrahedral gluings give two categorical pieces",
                "Extend the categorical partition through each simplex gate. Apply the "
                + "lower-cover theorem at the second ordinary subdivision."),
            Theorem("all-depth-lower-bound-from-rigid-subcomplex",
                "cover_lower_of_rigid_subcomplex",
                "Two rigid original vertices force two pieces at every depth",
                "A one-piece cover gives a contiguity chain to a constant. Its restriction "
                + "to the rigid subcomplex fixes both original vertices."),
            Theorem("stable-category-two-of-capped-cycle-tree",
                "stable_category_two_of_capped_cycle_gluing",
                "The stable category of a nonempty capped-cycle gluing is two",
                "Each block has a facet separating any two distinct vertices. All such facets "
                + "remain maximal in the gluing, so two original vertices give an all-depth "
                + "lower bound. The two-cover attains it at depth two."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string proof) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
            Blocks(Paragraph(Text(proof))),
            DescribeRole.Theorem);
}
