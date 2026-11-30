using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class FiniteFieldGraphIsomorphismDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static DocumentBlock Result(string id, string declaration, string title, string detail) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromLean(), AssessedProvenance.FromRepo(Survey),
            Blocks(Paragraph(Text(detail))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed-field matrix isomorphism and finite simple graph isomorphism.",
        H("Perfect evolution algebras in supplied natural coordinates"),
        Blocks(
            Paragraph(Text("The input matrix has its output coordinate in the row and its squared basis "
                + "vector in the column. Coordinatewise multiplication followed by the matrix gives the "
                + "bilinear product. Invertibility makes every vector a product with the all-ones vector.")),
            Result("matrix-to-graph", "matrix_isomorphic_iff_graph",
                "From structure matrices to finite simple graphs",
                "For a fixed finite field, choose one generator of its unit group for all dimensions. "
                + "Each point is a pair (i,a) of a basis index and a field unit. Arcs of the first color "
                + "multiply the unit by the generator. Every relation isomorphism therefore maps "
                + "(i,a) to (π(i),dᵢa). An arc of the second color from (i,a) to (j,b) requires "
                + "b = Cⱼᵢ a². Unit targets exclude zero coefficients. Testing at a = 1 recovers "
                + "the coefficient equation Cⱼᵢ dⱼ = dᵢ² Dπ(j),π(i), including zero entries. "
                + "The monomial theorem identifies these solutions with all multiplication-preserving "
                + "linear bijections. Each arc has a distinct pair of internal vertices. Their two "
                + "leaf counts record the ordered endpoint roles and the color. Each original vertex "
                + "has two leaves, so degree one identifies the attached leaves even in the presence "
                + "of isolated vertices or relation loops. The trivial unit group is allowed."),
            Result("graph-to-matrix", "incidence_isomorphic_iff_graph",
                "From finite simple graphs to structure matrices",
                "Costoya, Ligouras, Tocino and Viruel, Definition 3.2 and Lemma 3.6 "
                + "(arXiv:2002.03338v3), use one basis index per vertex and one per edge. "
                + "The structure matrix has two identity blocks and the vertex-edge incidence "
                + "block above the diagonal. Its determinant is one. The support of a vertex "
                + "column consists of its diagonal entry. The support of an edge column also "
                + "contains the two incident vertices. Permuting the support recovers adjacency, "
                + "and a graph isomorphism permutes both index sets and preserves the matrix."),
            Result("graph-vertex-bound", "graph_vertex_bound",
                "Size of the finite simple graph",
                "An arc is determined by its color, source index, target index and source unit. "
                + "There are n times the number of units original points and at most twice n squared "
                + "times the number of units arcs. The core has two vertices per arc. Each core vertex "
                + "has at most six leaves. The resulting bound is linear in the number of matrix "
                + "entries when the field is fixed."))), []);
}
