using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class FiniteFieldGraphIsomorphismDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldGraphIsomorphism.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static DocumentBlock Result(string id, string declaration, string title, string detail) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Survey),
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
                + "entries when the field is fixed. With u field units, the number of vertices "
                + "is at most 35 u (n² + 1)."),
            Result("dense-graph-correct", "graphAdjacency_correct",
                "Boolean adjacency matrix",
                "The enumeration lists each vertex once. An accepted arc contributes two internal "
                + "vertices. The vertices in the list are assigned consecutive indices, and the Boolean "
                + "entry at two indices records adjacency of their listed vertices."),
            Result("dense-graph-work", "forwardWork_bound",
                "Forward enumeration and output counts",
                "For n basis indices and u field units, p = n u. The enumeration considers "
                + "p + 4 p squared core descriptions. The dense adjacency matrix writes one bit "
                + "for every ordered pair of output vertices. Each candidate requires a bounded "
                + "number of fixed-field table accesses and comparisons. After enumeration, each "
                + "matrix cell uses the two stored vertex descriptions. The polynomial bounds "
                + "these counts in the number of input coefficients by "
                + "(u + 4u²)(n² + 1) + (35u(n² + 1))²."),
            Result("dense-incidence-correct", "incidenceArray_correct",
                "Incidence matrix in edge enumeration order",
                "For a graph on n consecutive indices, the edge list retains the adjacent pairs "
                + "whose first index is smaller than the second. This lists each undirected edge "
                + "exactly once. The dimension is n plus the edge count. Relabelling these indices "
                + "identifies every entry with the incidence construction."),
            Result("dense-incidence-work", "incidenceWork_bound",
                "Reverse enumeration and output counts",
                "The enumeration scans n squared pairs and stores at most n squared edges. "
                + "Each output entry uses equality of indices and, in the incidence block, the two "
                + "stored endpoints of its edge. The number of cells is bounded by (n + n squared) "
                + "squared. The bounds count scans and cells for explicit dense inputs. "
                + "A serialized machine-level time bound remains open."),
            Result("dense-graph-reduction", "dense_graph_reduction",
                "Isomorphism of the Boolean outputs",
                "A permutation of the dense Boolean adjacency matrices exists exactly when "
                + "the input multiplication products are linearly isomorphic. Here the fixed "
                + "generator and the unit-point enumerations are supplied."),
            Result("dense-incidence-reduction", "dense_incidence_reduction",
                "Isomorphism of the executable incidence outputs",
                "Both output matrices are invertible. Their multiplication products are "
                + "linearly isomorphic exactly when the input simple graphs are isomorphic.")), []));
}
