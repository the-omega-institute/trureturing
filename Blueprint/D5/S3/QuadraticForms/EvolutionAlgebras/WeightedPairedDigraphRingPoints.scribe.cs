using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class WeightedPairedDigraphRingPointsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.";
    private const string Digest = "Weighted paired graph automorphisms on permutation corners of commutative rings.";

    private static DocumentBlock Statement(string declaration, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Weighted paired digraphs over commutative rings"),
        Blocks(
            Paragraph(Text("The constant products on the two tagged vertex copies form a basis over any commutative ring. The weighted adjacency enters through the invertible block map (a,b) ↦ ((I + W)a + b,a).")),
            Statement("UnitWeights", "Weights on and off the graph",
                "Each edge weight is a unit and each off-edge weight is zero.", DescribeRole.Definition),
            Statement("automorphismMatrix", "Matrix of the actual action",
                "The matrix is taken in the natural basis on the two vertex copies.", DescribeRole.Definition),
            Statement("product_map", "Change of coefficients",
                "Entrywise application of a ring homomorphism to the product agrees with evaluating the transported product on transported inputs."),
            Statement("monomial", "Canonical permutation factors",
                "For arity at least two, preservation of mixed and constant basis products gives a complete orthogonal idempotent family indexed by the row permutations."),
            Statement("classify_corner", "Paired action on a nonzero factor",
                "With a loopless graph and unit edge weights, the forward permutation σ preserves the graph and acts on both vertex copies. Both basis vectors at v have the same phase λ(v), a root of λ(v)^(m−1) = 1 in the corner ring. Projected weights satisfy w(v,u)λ(u) = λ(v)w(σ(v),σ(u))."),
            Statement("recover_corner", "Scalar relative to a fixed lift",
                "If one vertex reaches all the others, fixing a group element with the same graph permutation leaves a unique scalar root relating its projected action to the given automorphism."),
            Statement("split_root_partition", "Idempotents from a split polynomial",
                "A polynomial split into distinct linear factors over the base field yields a complete idempotent partition of any ring-valued root. On each factor the root agrees with the corresponding base-field root."))));
}
