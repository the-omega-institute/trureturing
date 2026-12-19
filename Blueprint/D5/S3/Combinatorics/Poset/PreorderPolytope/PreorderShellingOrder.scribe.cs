using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.PreorderPolytope;

internal sealed class PreorderShellingOrderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/athanasiadischapoton2026preorders");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Encode all maximal chains by feasible words and prove the endpoint exchange.",
            "symbolic-finite-preorder-proof"),
        H("Maximal chains of preorder lattice points"),
        Blocks(
            Describe.Lean(DescribeId.Create("preorder-endpoint-exchange"),
                DeclarationHandle.Create(Module + ".exchange_at_first_difference"),
                H("Exchange at the first differing coordinate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take two feasible points in decreasing lexicographic order. Only the "
                    + "later point needs full weight. At the first coordinate where the "
                    + "earlier point is larger, intersect the tight ideals of the later point "
                    + "that contain that coordinate. The intersection contains a later "
                    + "coordinate where the later point has a surplus over the earlier point. "
                    + "Transferring one unit from that coordinate to the first differing "
                    + "coordinate preserves every ideal bound and gives an earlier point."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("preorder-word-facet-equivalence"),
                DeclarationHandle.Create(Module + ".wordFacetEquiv"),
                H("Feasible words parametrize all facets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "For a nonempty ground set, Athanasiadis and Chapoton give the "
                        + "correspondence for the lattice-point poset of the opposite preorder "
                        + "in the proof of Theorem 1.5 on p. 11. Taking the opposite preorder "
                        + "as input gives the correspondence for the original preorder. "
                        + "Lean implements it as an equivalence between feasible words and "
                        + "facets of the order complex.")),
                    Paragraph(Text(
                        "A face is a nonempty chain of feasible natural vectors in the "
                        + "coordinatewise order. Below full weight, increment a coordinate "
                        + "outside the union of tight ideals. Maximal chains start at zero "
                        + "and have one unit step at each rank through the size of the ground set.")),
                    Paragraph(Text(
                        "Reading the step coordinates gives a feasible word. Taking all prefix "
                        + "counts recovers the chain. Each facet has one more vertex than the "
                        + "size of the ground set."))),
                DescribeRole.Definition))));
}
