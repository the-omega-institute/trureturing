using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class ThetaSpnReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/ThetaSpnReduction.";

    private static DocumentBlock Result(string selector, string heading, string prose) =>
        Describe.Lean(
            DescribeId.Create("theta-spn-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + selector),
            H(heading),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reduction of arbitrary finite T5 subdivisions to the normalized three-branch copositive matrix.",
        H("Positive hub-edge padding and the full subdivision family"),
        Blocks(
            Result("pad_supported_positive_edge", "Subdividing a positive edge",
                "For each positive diagonal regularization, distribute the positive incident weight to the new vertex and join it to the old endpoint by a negative penalty edge. All old off-diagonal weights except the subdivided pair are preserved. Nonnegative coordinate duplication compresses the lift to the regularized matrix. Closedness of SPN supplies a regularization with a COP non-SPN lift whenever the original is a counterexample. The result is supported on the actual once-subdivided graph."),
            Result("spn_of_normalized_h3", "Arbitrary four-path realizations",
                "Each positive hub incidence can be padded on a genuine native subdivision. The number of positive off-diagonal incidences at the two hubs strictly decreases, with a positive direct hub edge counted once at each hub. Thus strong induction reaches nonpositive hub rows, and the finite shortening induction applies. The only new core hypothesis is COP-to-SPN for branchMatrix with every parameter positive."),
            Result("fourPaths", "The complete finite subdivision family",
                "The base T5 graph has one direct hub edge and three paths of length two. Each edge subdivision inserts a new vertex in exactly the path containing that edge and replaces the edge by two edges. Vertex equivalences transport the path representation. Induction over the finite subdivision construction covers every original or previously subdivided edge."),
            Result("spn_of_h3", "Every finite T5 subdivision",
                "For any finite T5 subdivision, every real COP matrix with its weak graph support is SPN, provided the normalized three-branch H3 theorem holds. This is the full family of the Open Problem in Shaked-Monderer, CP graphs and SPN graphs, Communications in Optimization Theory 2025, article 3, p. 9, DOI 10.23952/cot.2025.3. The sign-sensitive eliminations use the setting of arXiv:1604.02172v3, Lemmas 3.3–3.7 and 8.1–8.3. The body of On factor-width ranks, DOI 10.1016/j.laa.2026.09.011, is unavailable for an overlap check.")))));
}
