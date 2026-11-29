using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class WeightedPairedDigraphEvolutionAlgebraDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.";
    private const string Digest =
        "Weighted paired digraphs have perfect products and explicit field automorphisms.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static DocumentBlock Statement(string declaration, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Survey), Blocks(Paragraph(Text(explanation))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Weighted paired digraph evolution algebras over a field"),
        Blocks(
            Paragraph(Text("Let K be a field and V a finite vertex set. The coordinate space has a pair of basis "
                + "vectors eᵥ and fᵥ for each vertex v. A weight w(v,u) is a scalar in K. For the classification, "
                + "the relation R has no loops and w(v,u) is nonzero exactly when R(v,u) holds.")),
            Statement("productBasis", "The basis of constant products",
                "Let W send a coordinate vector a to the vector with u-coordinate ∑ᵥ w(v,u)a(v). "
                + "Transport the coordinate basis along (a,b) ↦ ((I + W)a + b,a). The inverse sends "
                + "(c,d) to (d,c − (I + W)d).", DescribeRole.Definition),
            Statement("product", "The weighted multilinear product",
                "For arity m, multiply the m input coordinates at each basis index and use this scalar as "
                + "the coefficient of the corresponding transported basis vector. Every mixed basis "
                + "tuple has product zero.", DescribeRole.Definition),
            Statement("product_e", "The constant product on the first copy",
                "For m > 0, the product of m copies of eᵥ is eᵥ + fᵥ + ∑ᵤ w(v,u)eᵤ."),
            Statement("product_f", "The constant product on the second copy",
                "For m > 0, the product of m copies of fᵥ is eᵥ. Together the two families of constant "
                + "products span the algebra."),
            Statement("Parameters", "Admissible permutations and phases",
                "A parameter consists of a directed graph automorphism σ and a phase λ(v) at each "
                + "vertex, with λ(v)^(m−1) = 1. For every v and u the weight identity is "
                + "w(v,u)λ(u) = λ(v)w(σ(v),σ(u)).", DescribeRole.Definition),
            Statement("classify", "Every field automorphism is a weighted paired permutation",
                "For m ≥ 2 and a loopless relation with exact weight support, every product-preserving "
                + "linear equivalence acts by an admissible parameter. It sends eᵥ to λ(v)e at σ(v) "
                + "and fᵥ to λ(v)f at σ(v). Independence of the constant products gives monomiality. "
                + "The support loops identify the first copy, and its matching edges force the same "
                + "permutation on the second copy. The loop coefficients impose the root condition. "
                + "The matching coefficients impose equality of the two phases at each vertex. "
                + "With one vertex and diagonal weight −1, the two constant products are fᵥ and eᵥ. "
                + "Swapping the tags then preserves the product."),
            Statement("actionAut", "The automorphism defined by an admissible parameter",
                "Over a commutative ring, for m > 0 each admissible parameter defines a product-preserving linear equivalence. "
                + "The weight equations preserve constant tuples and the permutation preserves "
                + "mixed tuples.", DescribeRole.Definition),
            Statement("actionAut_basis", "Action on the two coordinate vectors",
                "For m > 0, the automorphism sends eᵥ to λ(v)e at σ(v) and fᵥ to λ(v)f at σ(v)."),
            Statement("parametersEquiv", "The full field automorphism set",
                "If m ≥ 2 and the relation is loopless with exact weight support, the forward action is "
                + "a bijection from admissible parameters onto the actual automorphisms. Each image "
                + "of a first-copy basis vector determines its target index and its nonzero phase.",
                DescribeRole.Definition),
            Statement("phase_fiber", "A scalar relates any two lifts of a permutation",
                "Over a commutative ring, suppose all directed edge weights are units and every vertex "
                + "is related to a base vertex v₀ by the equivalence relation generated by the edges. "
                + "Given two admissible parameters over the same σ, there is a unique scalar ζ with "
                + "ζ^(m−1) = 1 such that the first phase equals ζ times the second phase at every vertex. "
                + "Cancelling the common unit edge weight equates the ratios at its endpoints. "
                + "The equality propagates along paths with edges traversed in either direction."),
            Statement("automorphismMulEquiv", "Realization by a prescribed group action",
                "Let H act by graph permutations and admissible phases. The phase for gh at v is the "
                + "phase for g at the image of v under h times the phase for h at v. Assume m ≥ 2, "
                + "looplessness, exact weight support, and a base vertex weakly connected to every vertex. If the "
                + "parameters distinguish elements of H, the permutations cover every liftable "
                + "permutation, and the kernel of the permutation action realizes every scalar root, "
                + "the action induces a group isomorphism from H to the full field automorphism group.",
                DescribeRole.Definition),
            Statement("IsSimple", "Simplicity of a multilinear product",
                "The span of the products is nonzero and every subspace that absorbs products "
                + "whenever it contains any one input is either zero or the whole space.",
                DescribeRole.Definition),
            Statement("simple_iff", "Simplicity is equivalent to strong connectivity of the weight support",
                "For m ≥ 2 and a nonempty finite vertex set, the product is simple exactly when "
                + "every vertex can reach every other along directed edges v → u with w(v,u) nonzero. "
                + "This includes arbitrary diagonal weights. If a root cannot reach some vertex, "
                + "the coordinate subspace on both tags of the reachable vertices is a nonzero proper "
                + "absorbing subspace. Conversely, a nonzero coordinate of an ideal element isolates "
                + "the corresponding constant product. The matched coordinates connect the two tags. "
                + "An edge between distinct vertices has coefficient w(v,u) and propagates membership "
                + "to the first-tag constant product of its target. A selfloop keeps the current "
                + "vertex. Strong connectivity gives every constant product, which together span "
                + "the whole coordinate space."),
            Statement("simple", "Simplicity under directed strong connectivity",
                "A strongly connected loopless graph with exact nonzero weight support gives a simple product."))));
}
