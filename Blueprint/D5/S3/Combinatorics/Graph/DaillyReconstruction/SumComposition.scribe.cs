using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DaillyReconstruction;

internal sealed class SumCompositionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/daillylehtila2025subgraphcompositions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The vertex labels of the spider with arm lengths 1, 4, and 20m+7 are uniquely determined by "
            + "the separate sum-composition at every order.",
        H("Reconstruction from Size-Indexed Sum-Compositions"),
        Blocks(
            Paragraph(Text("Dailly and Lehtilä define the order-t sum-composition S_t in Definition 1 and use these "
                + "individual queries in the proof of Theorem 21 on S_{1,1,k}. Section 6 asks about S_{1,k,ℓ} "
                + "with k>1 and large ℓ. Here k=4, and every order from 1 through 20m+13 remains available. The "
                + "printed S in Definitions 1 and 2 instead adds those vectors into a single vector.")),
            Node("connected-sets", "Connected induced sets at a given order", "connectedSetsAt",
                "For a finite vertex type, graph G, and natural n, retain exactly the finite vertex sets of "
                + "cardinality n whose induced graphs are connected. Each retained vertex set contributes once.", DescribeRole.Definition),
            Node("size-query", "Each coordinate of the order query", "sumComposition",
                "For a labeling f and a symbol a, sum the number of occurrences of a over all connected induced "
                + "n-vertex sets. Equal compositions from different induced sets supply separate contributions.", DescribeRole.Definition),
            Node("size-query-reconstruction", "Every order determines every label", "dailly_sumComposition_injective",
                "For every natural m and every symbol type Σ, the map from labelings f to the family of "
                + "sumComposition(G,f,i.val+1) indexed by i in Fin(|V(G)|) is injective, where G is the spider of "
                + "lengths 1, 4, and 20m+7. For each symbol, subtract the two vertex indicators as integers. The "
                + "full query, the size-two degree sum, and the all-but-one leaf-deletion query force the center "
                + "difference to be zero. All orders then force the weighted incidence polynomial to be zero. The "
                + "short-arm weight d lies between −1 and 1, so the polynomial kernel forces every remaining "
                + "difference to vanish. Testing the symbol at each vertex yields pointwise equality of the "
                + "labelings.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) => Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create(Owner + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
