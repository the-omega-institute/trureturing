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
                    "Take two feasible points of full weight. At the first coordinate where "
                    + "the earlier point is larger, intersect the tight ideals of the later "
                    + "point that contain that coordinate. The intersection contains a "
                    + "coordinate where the later point has a surplus. Transferring one unit "
                    + "from the surplus to the first coordinate preserves every ideal bound "
                    + "and gives a point earlier in decreasing lexicographic order."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("preorder-word-facet-equivalence"),
                DeclarationHandle.Create(Module + ".wordFacetEquiv"),
                H("Feasible words parametrize all facets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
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
