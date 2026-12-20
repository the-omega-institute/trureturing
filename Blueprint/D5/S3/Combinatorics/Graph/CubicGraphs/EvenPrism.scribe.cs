using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CubicGraphs;

internal sealed class EvenPrismDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMatchings/macajovamazak2026covering");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The indexed even prism and its cut bounds",
        H("The indexed even prism and its cut bounds"),
        Blocks(
            Paragraph(Text("The rung and two alternating rail equivalences index the three distinct base neighbors. This is the circular ladder used by Agarský. The physical realization uses the graph product of a cycle and the two-vertex complete graph.")),
            Describe.Lean(DescribeId.Create("three-le-cut"), DeclarationHandle.Create(Owner + "three_le_cut"),
                H("Every nontrivial prism cut has size at least three"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If one partition side contains a vertex and excludes another, at least three edges of the base cross. A split rail has two transitions, and a crossing rung or a crossing edge on the opposite rail supplies the third. If neither rail splits, all rungs cross. The indexed graph is isomorphic to the physical circular ladder."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("connected-delete-vertex"), DeclarationHandle.Create(Owner + "connected_delete_vertex"),
                H("The prism minus one vertex is connected"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The opposite rail stays intact, and every survivor reaches it directly or by a rung."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("base-adj-iff-unique-external"), DeclarationHandle.Create(Owner + "base_adj_iff_unique_external"),
                H("Base edges and replacement joins"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any base parts, with decidable equality on the part being replaced, a base adjacency across the parts is equivalent to a unique vertex in its fiber being adjacent to the outside endpoint. This holds for every selection and port assignment."))),
                DescribeRole.Theorem)), []));
}
