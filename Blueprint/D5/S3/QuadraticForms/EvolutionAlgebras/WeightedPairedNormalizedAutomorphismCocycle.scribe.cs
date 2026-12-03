using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class WeightedPairedNormalizedAutomorphismCocycleDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.";
    private const string WeightedFamily =
        "D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.";
    private const string Digest = "The normalized section and scalar cocycle of weighted paired automorphisms.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static DocumentBlock Statement(string name, string title, string text,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Survey), Blocks(Paragraph(Text(text))), role);

    private static DocumentBlock Definition(string name, string title, string text) =>
        Statement(name, title, text, DescribeRole.Definition);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("The central extension of normalized weighted paired automorphisms"),
        Blocks(
            Paragraph(Text("Question 43 in the survey by Kaygorodov, Martín González and Viruel asks which "
                + "automorphism group scheme results extend to higher arity. Consider a finite loopless directed "
                + "graph over a field K, with a root v₀ joined to every vertex by a weak path. Each edge "
                + "weight is a unit in K, and w(v,u) is zero off the graph. After any unital coefficient "
                + "map φ from K into a commutative ring S, the edge weights remain units and the off-graph "
                + "weights remain zero. The mixed basis products vanish. The two constant basis "
                + "products at v are eᵥ + fᵥ + ∑ᵤ w(v,u)eᵤ and eᵥ. Write n = m − 1 for arity m ≥ 2. "
                + "The binary background is Elduque and Labra, Evolution algebras, automorphisms, and graphs, "
                + "Theorem 3.2 and Example 3.5, arXiv:1902.02191.")),
            Definition("parametersGroup", "Composition of weighted lifts",
                "A lift acts on both tags by the same support permutation and the same vertex phase. "
                + "Composition of the q-lift after the r-lift takes the q-phase at r(v) times the r-phase at v."),
            Definition("liftable", "The liftable graph permutations",
                "Q₀ is the image of the group of admissible field parameters in the support automorphism group."),
            Definition("liftableQuotient", "Projection to the liftable group",
                "Keep the permutation and regard it as an element of Q₀."),
            Definition("scalar", "Scalar embedding",
                "A root of unity gives the identity permutation with that same phase at every vertex."),
            Definition("normalizedSection", "The normalized rational lift",
                "On every quotient fibre choose its unique parameter with phase one at v₀. Weak connectivity "
                + "makes the edge weight ratios determine every normalized phase from its root value."),
            Definition("multiplier", "Root evaluation",
                "The multiplier c(q,r) is the phase of the normalized q-lift at r(v₀). The r-lift acts first."),
            Statement("normalized_cocycle", "The normalized cocycle identity",
                "The values c(1,q) and c(q,1) are one. Evaluating the composition law on a third translate of "
                + "the root gives c(q,r)c(qr,t) = c(r,t)c(q,rt)."),
            Statement("central_extension", "Exactness and the rational section",
                "The scalar embedding is injective and central, and its image is the kernel of the permutation "
                + "projection, a surjective group homomorphism onto Q₀. The section is a set-theoretic right "
                + "inverse to this group projection, takes the identity to the identity, and has phase one "
                + "at v₀ for every label. Every lift is its normalized section value times its original "
                + "root phase. The section satisfies s(q)s(r) = scalar(c(q,r))s(qr), so in the resulting "
                + "coordinates (q,z)(r,y) = (qr,zy c(q,r))."),
            Paragraph(Text("For m ≥ 2 with loopless support and weights nonzero exactly on the edges, "),
                Ref(WeightedFamily + "parametersEquiv"),
                Text(" gives a bijective action of the weighted parameters onto the field automorphisms. "
                    + "The same action preserves multiplication by GroupAction.actionHom for the parameter "
                    + "group, so it identifies the two groups.")),
            Definition("ringLift", "The scalar twist of a lift",
                "Over a coefficient algebra, a labelled lift acts by the base-changed normalized parameter "
                + "multiplied by the supplied scalar root."),
            Statement("ring_lift_mul", "The law on a single ring factor",
                "Over every coefficient algebra and in positive arity, the product of scalar-twisted "
                + "lifts has label qr and scalar zy times the image of c(q,r)."),
            Definition("rowLabel", "Row permutation",
                "The matrix row convention uses the inverse of the permutation acting on the two tagged copies."),
            Statement("liftable_corner", "A unique label and scalar on a nonzero corner",
                "For the finite loopless family in arity at least two, each nonzero canonical permutation "
                + "idempotent has a unique label in Q₀ and a unique scalar root in its corner ring. "
                + "The corner action is the base-changed normalized lift of that label times the corner "
                + "scalar. On both tagged copies its coefficients are units along the labelled permutation "
                + "and vanish off its graph."),
            Definition("RingPoints", "Idempotents and a scalar over a ring",
                "A point consists of a complete orthogonal family of idempotents indexed by Q₀ and one "
                + "scalar root in the coefficient ring. Its corner projections give one scalar on each "
                + "piece, including the unique scalar in any zero factor."),
            Definition("ringPointsEquiv", "The full ring-valued classification",
                "The labelled pieces assemble to a unique automorphism by summing each scalar-twisted "
                + "action weighted by its idempotent. Conversely its canonical permutation idempotents "
                + "vanish outside the liftable row labels, and the corner scalars glue to the unique "
                + "global root. This applies to every commutative coefficient algebra, including "
                + "nonreduced algebras and the zero ring."),
            Definition("ringPointsMap", "Change of coefficient algebra",
                "Apply the ring map to each label idempotent and to the scalar root."),
            Statement("ring_points_basechange", "Naturality on coordinates",
                "For every coefficient homomorphism, reconstruction on a transported vector equals "
                + "transport of the original action. This gives entrywise base change on the natural basis."),
            Statement("ring_points_mul", "Multiplication on the common refinement",
                "For points (e,z) and (f,y), act by (f,y) first. At every vector and coordinate the "
                + "composite is the sum over all ordered label pairs (q,r) of the action with label qr "
                + "and scalar zy φ(c(q,r)), evaluated at that vector and coordinate and multiplied by "
                + "e(q)f(r). The coefficient φ(c(q,r)) is the image of the field root under Mathlib's "
                + "restrictRootsOfUnity."))));
}
