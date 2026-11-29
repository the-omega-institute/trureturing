using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class ScaledWeightedPairedDigraphDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.";
    private const string Digest = "Row-scaled weighted paired digraph products and their permutation corners.";

    private static DocumentBlock Statement(string declaration, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Row-scaled weighted paired digraph products"),
        Blocks(
            Paragraph(Text("Over a commutative ring, each vertex is represented by two tagged basis vectors e(v) and f(v). The left and right constant products in positive arity are d(v)·(e(v) + f(v) + Σ(w) b(v,w)e(w)) and d(v)·e(v), respectively. Mixed basis tuples vanish. These products form a basis because the weighted paired product basis is scaled by units.")),
            Statement("productBasis", "Scaled product basis",
                "Scale each vector in the weighted paired product basis by the unit of its vertex.", DescribeRole.Definition),
            Statement("product_constant", "Constant products",
                "In positive arity the product of identical natural basis vectors is the corresponding vector of the scaled product basis."),
            Statement("product_map", "Change of coefficient ring",
                "Applying a ring map to the output gives the product of the mapped inputs with the mapped weights and row units."),
            Statement("Parameters", "Graph permutation and source phases",
                "The phase a(v) is a unit with power a(v)^(m−1) = d(v)/d(σ(v)). The equation b(v,w)a(w) = a(v)b(σ(v),σ(w)) holds for every ordered pair.", DescribeRole.Definition),
            Statement("actionLinear_apply", "Paired coordinate action",
                "On either tag at the destination σ(v), the output coordinate is a(v) times the input coordinate at the corresponding tag at v."),
            Statement("actionAut", "Constructing the paired automorphism",
                "In positive arity the parameter equations suffice for an automorphism of the scaled product over any commutative ring, including the zero ring.", DescribeRole.Definition),
            Statement("monomial", "Canonical permutation corners",
                "In arity at least two the matrices of an automorphism and its inverse determine a complete orthogonal idempotent partition indexed by row permutations."),
            Statement("classify_corner", "Recovering the scaled parameters",
                "Assume the graph is loopless, each edge weight is a unit, and each weight is zero off the edge relation. On every nonzero corner of an automorphism in arity at least two, these hypotheses recover a graph automorphism σ. The corner row permutation is the inverse of its paired permutation. The projected action agrees with the paired coordinate action of unit phases satisfying the power and weight equations with the projected row units and weights."))));
}
