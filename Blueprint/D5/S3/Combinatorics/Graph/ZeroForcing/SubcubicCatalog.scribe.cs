using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicCatalogDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite graph catalog can certify coverage by checking every permitted one-vertex augmentation.",
        H("Coverage certificates for connected subcubic graphs"),
        Blocks(
            Entry("decode", "Decode unordered edges", DescribeRole.Definition,
                "Interpret a natural number as a bit code for the strict lower triangle of an undirected adjacency matrix on Fin n."),
            Entry("Certificates", "Augmentation certificates", DescribeRole.Definition,
                "For each proposed neighborhood of the new vertex, supply a child graph code and the images of the vertices, packed in base n plus one."),
            Entry("checkRow", "Check a parent row", DescribeRole.Definition,
                "For each nonempty neighborhood of size at most three made of vertices of degree at most two in the parent, verify membership of the child code in the next catalog. Verify that the supplied vertex map is injective and preserves adjacency in both directions."),
            Entry("Covers", "Coverage up to graph isomorphism", DescribeRole.Definition,
                "Every connected simple graph on Fin n with decidable adjacency and maximum degree at most three is isomorphic to a graph encoded by some entry in the catalog."),
            Entry("covers_one", "The singleton base case", DescribeRole.Theorem,
                "The one-element list containing code zero covers the connected subcubic graphs of order one."),
            Entry("covers_succ", "From checked augmentations to coverage", DescribeRole.Theorem,
                "For positive n, assume the parent list covers order n and that each parent has a certificate row passing the check against the child list. Then the child list covers order n plus one. Delete a vertex of the input graph while preserving connectivity by choosing a spanning-tree leaf. Relabel the induced graph via its parent representative. All the neighbors of the deleted vertex have degree at most two after deletion. Restoring the vertex is one of the checked augmentations. The two finite vertex sets have the same cardinality, so the checked injective adjacency equivalence yields a graph isomorphism."),
            Entry("covers_through_six", "Checked catalogs through order six", DescribeRole.Theorem,
                "For every positive order at most six, there exists a catalog containing an isomorphic copy of every connected subcubic graph. The five augmentation levels check 1, 3, 14, 45, and 117 neighborhoods, respectively."),
            Entry("catalog", "Catalog masks through order ten", DescribeRole.Definition,
                "The catalog contains 1, 1, 2, 6, 10, 29, 64, 194, 531, and 1733 edge masks in orders one through ten, respectively."),
            Entry("covers_through_ten", "Coverage through order ten", DescribeRole.Theorem,
                "For each parent at orders six through nine, enumerate the singletons, pairs, and triples among vertices with degree below three. For each such sublist, decode the corresponding child index and packed permutation. The checker validates the child index and compares every unordered vertex pair, including the new vertex. The four levels check 384, 1158, 4069, and 13807 augmentations, respectively. Equality of the parent list with the preceding level gives coverage by induction. The concrete checked instance is catalog at orders one through ten. For example, the unique augmentation of the order-one mask 0 is checked against the order-two edge mask 1 and used in covers_succ. The packed checks continue the same coverage argument through order ten. SubcubicMinimum.small_component_bound uses covers_through_ten to obtain the representative code and graph isomorphism needed to transport the verified score."))));

    private static DocumentBlock Entry(string name, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("subcubic-catalog-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
