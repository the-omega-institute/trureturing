using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Bipartite;

internal sealed class EndpointMatchingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Matroids/Bipartite/EndpointMatching.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/openproblemgarden2007aharoni");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two endpoint matroids recover the matchings and the minimum vertex cover cost.",
        H("Endpoint matroids and bipartite matchings"),
        Blocks(
            Definition("endpoint-matroid", "endpointMatroid", "One endpoint matroid",
                "Pull the free matroid back along the endpoint map. An edge set is independent exactly when its endpoint map is injective there."),
            Definition("split-cost", "splitCost", "Cost of an edge split",
                "Add the natural-number conversions of the two extended ranks. Measure the selected edges in the left endpoint matroid and the remaining edges in the right endpoint matroid."),
            Definition("covers", "Covers", "Vertex cover",
                "Each edge has its left endpoint in the left vertex set or its right endpoint in the right vertex set."),
            Describe.Lean(DescribeId.Create("endpoint-matroid-reduction"),
                DeclarationHandle.Create(Owner + "reduction"), H("Ranks, matchings and covers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Take any edge type E with maps into finite vertex classes L and R. For either side, the rank of every set of edges is the cardinality of its image on that side. A set of edges is independent in both matroids exactly when distinct edges in the set have distinct endpoints on both sides.")),
                    Paragraph(Text("For every edge split U and its complement, the image of U on the left and the image of the complement on the right cover every edge. The cover has the same cost as the split. Conversely, given a cover A and B, take U to be the edges whose left endpoint is in A. Then the left image of U lies in A, and the right image of the complement lies in B. The two image inclusions bound the split cost by the size of the cover.")),
                    Paragraph(Text("The two comparisons give equal minimum costs in finite bipartite graphs. The reduction uses finite endpoint classes and permits an arbitrary edge type and repeated endpoint pairs. In the simple bipartite graph case, indexing the actual edge set makes the endpoint pair injective. Empty sides and empty parts of a split are included."))),
                DescribeRole.Theorem))));

    private static DocumentBlock.Describe Definition(string id, string declaration, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);
}
